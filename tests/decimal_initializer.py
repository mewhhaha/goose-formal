"""Shared helpers for checks that must fail with one exact error."""


def require(condition, label):
    if not condition:
        raise ValueError(label)


def reject(label, operation, *args):
    try:
        operation(*args)
    except ValueError as error:
        if str(error) == label:
            return
        raise
    raise AssertionError(f"accepted {label}")
