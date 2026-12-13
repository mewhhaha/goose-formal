LOCAL_GOOSEW := ../goose-to-wasm/build/bin/goosew
GOOSEW ?= $(if $(wildcard $(LOCAL_GOOSEW)),$(LOCAL_GOOSEW),goosew)
BINARY ?= $(dir $(realpath $(shell command -v "$(GOOSEW)")))stdlib/binary.goose
CC = clang

build/extract: src/main.goose src/ir.goose src/lower.goose Makefile
	@mkdir -p build
	@"$(GOOSEW)" --version | grep -q '^goose-to-wasm v2026\.6-2 ' || { echo 'Set GOOSEW to goosew v2026.6-2' >&2; exit 1; }
	"$(GOOSEW)" src/main.goose --target c -o build/extract.c
	$(CC) -std=gnu11 build/extract.c -lm -ldl -pthread -o $@

.PHONY: range wasm
range:
	GOOSEW="$(GOOSEW)" ./gooxedo verify "$(BINARY)" range_ok examples/range

wasm:
	GOOSEW="$(GOOSEW)" ./gooxedo verify "$(BINARY)" range_ok examples/range --wasm -O2

.PHONY: test
test:
	GOOSEW="$(GOOSEW)" python3 tests/check.py "$(GOOSEW)"
