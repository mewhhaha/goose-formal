# Verify a Goose module with Bend laws

Run these commands from the Gooxedo checkout with its
[prerequisites](../../README.md#prove-a-standard-library-function).
The example only needs the Goose source, two law files and the batch plan.
Copy them to a new directory so you can edit them freely.

```sh
d=$(mktemp -d)
cp examples/calendar/*.goose examples/calendar/*.bend examples/calendar/plan.json "$d"
./gooxedo model "$d/calendar.goose" weekday --library
./gooxedo verify "$d/calendar.goose" weekday "$d/weekday.bend" --wasm -O2
```

The model gives the parameter order and result type for `Model.run`.
For a Boolean result, `Some{False{}}` means the function returned false.
An undefined evaluation has no result. [weekday.bend](weekday.bend)
requires the exact result for every input, including invalid days.
[holidays.bend](holidays.bend) checks the two holiday cases separately.

## Check the entire module and replay it

```sh
./gooxedo batch "$d/calendar.goose" "$d/plan.json" --complete --wasm -O2 > "$d/report"
cat "$d/report"
receipt=$(tail -n 1 "$d/report")
./gooxedo replay "$receipt"
```

Expect two checked functions with three named laws. The batch shares one
compilation. Each function has its own archived law, generated proof and
BendTT verdict. Full replay recompiles and checks those artifacts.

## Try a false law

```sh
sed 's/6n/7n/' examples/calendar/weekday.bend > "$d/weekday.bend"
./gooxedo verify "$d/calendar.goose" weekday "$d/weekday.bend" --wasm -O2
```

This includes Saturday. Gooxedo points to the declaration in
`calendar.goose`, the law in `weekday.bend` and the failing case
`day = 6n`. The failed run issues no receipt. Full replay of the earlier receipt
now reports `LAWS.bend mismatch`. You can still check the archived
proof with `./gooxedo replay "$receipt" --kernel-only`.

## Try an unsupported program

```sh
cat > "$d/until.goose" <<'GOOSE'
export recursive fn until(day: i64) -> bool {
    if day == 0 { return false; }
    return until(day - 1);
}
GOOSE
./gooxedo verify "$d/until.goose" until --auto --library
```

The extractor reports a recursive call graph before proof search begins.
An unsupported program and an unsuccessful proof both leave the function
unverified. In general a failed proof attempt alone cannot establish
that a law is false.
