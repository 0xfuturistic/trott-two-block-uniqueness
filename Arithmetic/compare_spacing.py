"""Compare all moduli, orbit sizes and directed gaps with the archived trace."""
from pathlib import Path

import periods
import spacing


def main():
    rows = []
    spacing.check(lambda *row: rows.append(row))
    pending = iter(rows)

    def verify(*row):
        expected = next(pending, None)
        if expected != row:
            raise ArithmeticError(("mismatch", expected, row))

    periods.check(verify)
    if next(pending, None) is not None:
        raise ArithmeticError("period checker omitted one or more trials")
    trace = Path(__file__).resolve().parents[1] / "Checked" / "spacing.tsv"
    header = "k\tr\ts\tM\tsize_U\tsize_V\tg_minus\tg_plus\n"
    table = header + "".join("\t".join(map(str, row)) + "\n" for row in rows)
    if table != trace.read_text(encoding="utf-8"):
        raise ArithmeticError("Both methods agree but the archived trace differs")
    print(f"Both methods and the archived trace agree on all {len(rows)} trials.")


if __name__ == "__main__":
    main()
