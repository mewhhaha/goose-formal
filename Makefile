LOCAL_GOOSEW := ../goose-to-wasm/build/bin/goosew
GOOSEW ?= $(if $(wildcard $(LOCAL_GOOSEW)),$(LOCAL_GOOSEW),goosew)
BINARY ?= $(dir $(realpath $(shell command -v "$(GOOSEW)")))stdlib/binary.goose
SELFHOST ?= ../goose-to-wasm/selfhost
CC = clang

build/extract: src/main.goose src/ir.goose src/lower.goose Makefile
	@mkdir -p build
	@"$(GOOSEW)" --version | grep -q '^goose-to-wasm v2026\.6-2 ' || { echo 'Set GOOSEW to goosew v2026.6-2' >&2; exit 1; }
	"$(GOOSEW)" src/main.goose --target c -o build/extract.c
	$(CC) -std=gnu11 -O2 build/extract.c -lm -ldl -pthread -o $@

.PHONY: range wasm compiler transforms read
range:
	GOOSEW="$(GOOSEW)" ./gooxedo verify "$(BINARY)" range_ok examples/range

read:
	GOOSEW="$(GOOSEW)" ./gooxedo verify "$(BINARY)" read_u8 examples/read_u8 --params "const u8[:],i64" --wasm -O2
	GOOSEW="$(GOOSEW)" ./gooxedo verify "$(BINARY)" read_i8 examples/read_i8 --params "const u8[:],i64" --wasm -O2
	GOOSEW="$(GOOSEW)" ./gooxedo verify "$(BINARY)" read_u8 examples/reader --params "Reader&" --wasm -O2
	GOOSEW="$(GOOSEW)" ./gooxedo verify "$(BINARY)" read_bytes examples/read_bytes --params "const u8[:],i64,i64" --wasm -O2
	GOOSEW="$(GOOSEW)" ./gooxedo verify "$(BINARY)" read_bytes examples/reader_bytes --params "Reader&,i64" --wasm -O2
	GOOSEW="$(GOOSEW)" ./gooxedo verify "$(BINARY)" read_name examples/read_name --params "const u8[:],i64,i64" --wasm -O2
	GOOSEW="$(GOOSEW)" ./gooxedo verify "$(BINARY)" read_name examples/reader_name --params "Reader&,i64" --wasm -O2

wasm:
	GOOSEW="$(GOOSEW)" ./gooxedo verify "$(BINARY)" range_ok examples/range --wasm -O2

compiler:
	GOOSEW="$(GOOSEW)" ./gooxedo verify "$(SELFHOST)/lexer.goose" lex_digit examples/lexer --wasm -O2
	GOOSEW="$(GOOSEW)" ./gooxedo verify "$(SELFHOST)/codegen_c_split.goose" cc_split_word examples/word --wasm -O2

transforms:
	GOOSEW="$(GOOSEW)" ./gooxedo verify "$(SELFHOST)/main.goose" opt_flip_cmp examples/flip --module "$(SELFHOST)/optimizer.goose" --wasm -O2
	GOOSEW="$(GOOSEW)" ./gooxedo verify "$(SELFHOST)/main.goose" cg_invert_comparison examples/invert --module "$(SELFHOST)/codegen.goose" --wasm -O2

.PHONY: test
test:
	GOOSEW="$(GOOSEW)" python3 tests/check.py "$(GOOSEW)" "$(SELFHOST)"
