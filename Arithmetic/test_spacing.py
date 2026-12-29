"""Small direct tests. Run python3 -B test_spacing.py with spacing.py alongside."""
import unittest
from unittest.mock import patch
import spacing


class SpacingTest(unittest.TestCase):
    def test_all_small_circles(self):
        for M in range(1, 8):
            subsets = [[x for x in range(M) if mask >> x & 1] for mask in range(1, 1 << M)]
            for U in subsets:
                for V in subsets:
                    plus = min((u-v) % M for u in U for v in V)
                    minus = min((v-u) % M for u in U for v in V)
                    self.assertEqual(spacing.gaps(U, V, M), (plus, minus), (U, V, M))

    def test_transient_and_ties(self):
        self.assertEqual(spacing.orbit(1, 2, 8), [0, 2, 4])
        self.assertEqual(spacing.gaps([2, 4], [3, 4], 10), (0, 0))

    def test_thresholds(self):
        self.assertTrue(spacing.passes(7, 13, 13, 7))
        self.assertFalse(spacing.passes(7, 13, 12, 7))
        self.assertFalse(spacing.passes(7, 13, 13, 6))
        self.assertFalse(spacing.passes(7, 15, 13, 7))
        self.assertFalse(spacing.passes(414, 656, 482, 414))
        self.assertTrue(spacing.passes(414, 656, 5858, 414))

    def test_reject_failed_search(self):
        with patch.object(spacing, "modulus", return_value=1):
            with self.assertRaisesRegex(ArithmeticError, "unresolved pair"):
                spacing.check()


if __name__ == "__main__":
    unittest.main()
