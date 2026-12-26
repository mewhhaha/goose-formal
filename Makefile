LOCAL_GOOSEW := ../goose-to-wasm/build/bin/goosew
GOOSEW ?= $(if $(wildcard $(LOCAL_GOOSEW)),$(LOCAL_GOOSEW),goosew)
BINARY ?= $(dir $(realpath $(shell command -v "$(GOOSEW)")))stdlib/binary.goose
SELFHOST ?= ../goose-to-wasm/selfhost
CC = clang
# Goosew -> Wasm -> wtime-aot on Linux x86-64. Clang elsewhere and as a control.
# Keep this default equal to DEFAULT in tools/extractor.py.
GOOXEDO_EXTRACTOR ?= $(if $(filter Linux-x86_64,$(shell uname -s)-$(shell uname -m)),wtime,clang)
ifeq ($(GOOXEDO_EXTRACTOR),wtime)
EXTRACT = build/extract-wtime
else ifeq ($(GOOXEDO_EXTRACTOR),clang)
EXTRACT = build/extract
else
$(error GOOXEDO_EXTRACTOR must be clang or wtime)
endif

.PHONY: extractor compare-extractors
extractor: $(EXTRACT)

compare-extractors: build/extract build/extract-wtime
	GOOSEW="$(GOOSEW)" python3 tests/extractors.py "$(SELFHOST)"

build/extract-wtime: src/main.goose src/ir.goose src/lower.goose src/names.goose src/variables.goose Makefile tools/wtime-extractor.sh
	@bash tools/wtime-extractor.sh

build/extract: src/main.goose src/ir.goose src/lower.goose src/names.goose src/variables.goose Makefile
	@mkdir -p build
	@"$(GOOSEW)" --version | grep -q '^goose-to-wasm v2026\.6-2 ' || { echo 'Set GOOSEW to goosew v2026.6-2' >&2; exit 1; }
	@set -eu; \
	tmp=$$(mktemp -d build/extract.XXXXXX); \
	trap 'rm -rf "$$tmp"' EXIT; \
	"$(GOOSEW)" src/main.goose --target c -o "$$tmp/extract.c"; \
	$(CC) -std=gnu11 -O2 "$$tmp/extract.c" -lm -ldl -pthread -o "$$tmp/extract"; \
	mv -f "$$tmp/extract.c" build/extract.c; \
	mv -f "$$tmp/extract" "$@"

.PHONY: range wasm compiler interfaces contracts automatic transforms read words cursors floats helpers write binary arithmetic
range:
	GOOSEW="$(GOOSEW)" ./gooxedo verify "$(BINARY)" range_ok examples/range

BINARY_PLANS = examples/read.json examples/helpers.json examples/words.json \
               examples/floats.json examples/cursors.json examples/write.json

arithmetic:
	GOOSEW="$(GOOSEW)" ./gooxedo batch examples/arithmetic/arithmetic.goose examples/arithmetic/plan.json --complete --wasm -O2

binary:
	GOOSEW="$(GOOSEW)" ./gooxedo batch "$(BINARY)" $(BINARY_PLANS) --check-calls --wasm -O2

read:
	GOOSEW="$(GOOSEW)" ./gooxedo batch "$(BINARY)" examples/read.json --wasm -O2

write:
	GOOSEW="$(GOOSEW)" ./gooxedo batch "$(BINARY)" examples/write.json --wasm -O2

words:
	GOOSEW="$(GOOSEW)" ./gooxedo batch "$(BINARY)" examples/words.json --wasm -O2

cursors:
	GOOSEW="$(GOOSEW)" ./gooxedo batch "$(BINARY)" examples/cursors.json --wasm -O2

floats:
	GOOSEW="$(GOOSEW)" ./gooxedo batch "$(BINARY)" examples/floats.json --wasm -O2

helpers:
	GOOSEW="$(GOOSEW)" ./gooxedo batch "$(BINARY)" examples/helpers.json --wasm -O2

wasm:
	GOOSEW="$(GOOSEW)" ./gooxedo verify "$(BINARY)" range_ok examples/range --wasm -O2

compiler:
	GOOSEW="$(GOOSEW)" ./gooxedo batch "$(SELFHOST)/main.goose" examples/compiler.json --coverage "$(SELFHOST)" --wasm -O2

interfaces:
	GOOSEW="$(GOOSEW)" ./gooxedo frontend --source "$(SELFHOST)/main.goose" --tree "$(SELFHOST)" --bodies --prove-abi --prove-growth --prove-entry --prove-literals --prove-rounding --prove-cursor --prove-stamp --prove-summary --prove-append --prove-division -O0
	GOOSEW="$(GOOSEW)" ./gooxedo frontend --source "$(SELFHOST)/main.goose" --tree "$(SELFHOST)" --prove-abi --prove-growth --prove-entry --prove-literals --prove-rounding --prove-cursor --prove-stamp --prove-summary --prove-append --prove-interner -O2 --prove-layouts --prove-reads --prove-writes --prove-control --prove-bindings --prove-presence --prove-casts --prove-division --prove-shifts --prove-bitwise --prove-modules --prove-lexer --prove-precedence

automatic:
	GOOSEW="$(GOOSEW)" ./gooxedo batch "$(SELFHOST)/main.goose" examples/automatic.json --wasm -O2

contracts:
	GOOSEW="$(GOOSEW)" ./gooxedo batch "$(SELFHOST)/main.goose" examples/contracts.json --wasm -O2

transforms:
	GOOSEW="$(GOOSEW)" ./gooxedo batch "$(SELFHOST)/main.goose" examples/transforms.json --wasm -O2

.PHONY: m1-test m1-goals m1-callers bitmap-test set-live-test test
bitmap-test:
	GOOSEW="$(GOOSEW)" python3 tests/bitmap.py --selfhost "$(SELFHOST)"

set-live-test:
	GOOSEW="$(GOOSEW)" python3 tests/set_live.py "$(SELFHOST)"

m1-test:
	python3 tests/row_push.py "$(GOOSEW)" "$(SELFHOST)"

m1-callers: extractor
	python3 tests/row_callers.py "$(GOOSEW)" "$(SELFHOST)"

# Generate proof obligations for each M1 body. Drafts are not proofs.
m1-goals:
	GOOSEW="$(GOOSEW)" ./gooxedo goals "$(SELFHOST)/main.goose" operation_ident --contracts examples/row_push/ident/conditions.json --module "$(SELFHOST)/checker_operations.goose" --wasm -O2
	GOOSEW="$(GOOSEW)" ./gooxedo goals "$(SELFHOST)/main.goose" new_node --contracts examples/row_push/node/new_node.json --module "$(SELFHOST)/model.goose" --wasm -O2
	GOOSEW="$(GOOSEW)" ./gooxedo goals "$(SELFHOST)/main.goose" parse_node --contracts examples/row_push/node/parse_node.json --module "$(SELFHOST)/parser.goose" --wasm -O2
	GOOSEW="$(GOOSEW)" ./gooxedo goals "$(SELFHOST)/main.goose" life_new_set --module "$(SELFHOST)/checker_lifetimes.goose" --wasm -O2
	GOOSEW="$(GOOSEW)" ./gooxedo goals "$(SELFHOST)/main.goose" cg_local --contracts examples/row_push/local/conditions.json --module "$(SELFHOST)/codegen.goose" --wasm -O2

test:
	GOOSEW="$(GOOSEW)" python3 tests/check.py "$(GOOSEW)" "$(SELFHOST)"
