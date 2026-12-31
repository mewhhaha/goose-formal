"""Stable placement for the partial proofs in both regression plans."""

import hashlib


# Keep the current shared full proofs in one job apiece. These are scheduling
# hints only. New names need no entry and removed names schedule no work.
HOMES = (
    """
        cc_channel_target cc_empty_global_owner_init cc_field_index cc_flat_relative_image cc_helper_indirect
        cc_image_padding cc_indirect cc_is_packed cc_map_value cc_run_skip cc_run_writer cc_stage_leave
        cc_transfer_width cc_tuple_channels cg_branch cg_forward_result_channel cg_image_owner
        cg_member_memory_offset cg_region_value lex_float_integer life_mark_cell_read
        life_nearest_recursive_slow life_root_relation lin_real_fn parse_error parse_next region_sum
        source_spmd_find_file validation_value_type
    """.split(),
    """
        cc_has_capture cg_push_parameter_use cg_region_call check_flow_set_full check_logical_apply
        check_mark_literal_binding life_class_slot life_depth_note life_same_path life_summary_insert
        life_target_activation lin_clear_empties lin_release_scope_claims lin_set location_token
        operation_reject_if operation_return operation_variant_arm opt_kill_mutable_arrays parse_accept
        parse_angle_end parse_expect validation_checkfree validation_thread_call_target wchk_commit_guses
        wchk_set_fn_syms ws_apply_post_cg_flags
    """.split(),
    """
        cc_inline_argument cc_queue_declaration cg_byte_record_bound cg_callback_expression
        cg_capture_arguments cg_closure cg_emit_coro_frame_ptr cg_emit_in_span cg_frame_tail_destination
        cg_index_add_scaled cg_inline_argument cg_literal_saved cg_named_result cg_publish_header
        cg_record_prefix cg_resolve_location cg_resolve_pointer cg_sp_call_fix cg_sp_resolve_params
        cg_sroa_has_padding cg_symbol_address cg_temporary cg_wire_add_i64 check_flow_set check_names_storage
        check_set_assigned check_set_narrowed coro_path_pop life_bump_gval_cell life_mod_map_get
        life_par_vis_mark life_summary_base_hash life_summary_seen lin_in_trusted node_layout_aux
        parse_refresh thread_queue_declaration wB_slice_repoint ws_restore_pre_cg_flags
    """.split(),
)


def callees(requests, compiler):
    """Expand full proofs only. Partial callees have their own rows in the graph."""
    called, pending = set(), list(requests)
    while pending:
        new = {name.lstrip("+") for name in pending.pop().get("known", ())} - called
        called.update(new)
        pending.extend(compiler[name] for name in new if name in compiler)
    return called


def components(requests, compiler):
    names = {r["function"] for r in requests}
    if len(names) != len(requests):
        raise AssertionError("a function is listed twice")
    if repeated := compiler.keys() & names:
        raise AssertionError(f"proved in full too: {sorted(repeated)}")
    # Connect partial callers and callees in both directions. Two callers
    # sharing only a full proof may still run in different jobs.
    edges = {name: set() for name in names}
    leaves = set()
    for request in requests:
        name = request["function"]
        called = callees([request], compiler)
        if missing := called - compiler.keys() - names:
            raise KeyError(f"{name} requires unknown proofs {sorted(missing)}")
        partial = called & names
        if not partial:
            leaves.add(name)
        for other in partial:
            edges[name].add(other)
            edges[other].add(name)
    while edges:
        pending, group = {next(iter(edges))}, set()
        while pending:
            name = pending.pop()
            group.add(name)
            pending.update(edges.pop(name) - group)
        yield group, min(group & leaves or group)


def partition(requests, compiler):
    # Maximize retained assignments within each connected component. A tie goes
    # to the lower shard number. No decision depends on other components' loads.
    parts = [set() for _ in HOMES]
    for group, anchor in components(requests, compiler):
        votes = [len(group.intersection(names)) for names in HOMES]
        if any(votes):
            index = votes.index(max(votes))
        else:
            # Use a stable hash of a leaf callee (any member for a cycle).
            index = int.from_bytes(hashlib.sha256(anchor.encode()).digest(), "big") % len(parts)
        parts[index].update(group)
    return parts
