import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
import fastpass

ORIGINAL = 'import Mathlib\n\ntheorem OMA.solution : True := by\n  sorry\n'

class FastpassTests(unittest.TestCase):
    def setup_repo(self, root):
        (root/'tools').mkdir(); (root/'tools/oma.sh').touch()
        (root/'proofs').mkdir(); (root/'proofs/demo.lean').write_text(ORIGINAL)
        (root/'.oma/leases').mkdir(parents=True); (root/'.oma/leases/demo').write_text('lease')
        return root/'proofs/demo.lean', root/'.oma/fastpass/demo.json'

    def test_target_preserved(self):
        text = fastpass.candidate(ORIGINAL, ('rfl','simp'))
        self.assertTrue(text.startswith(ORIGINAL.split('  sorry')[0]))
        self.assertNotIn('sorry', text)
        self.assertIn('(rfl) <;> done', text)

    def test_refuses_multiple_holes(self):
        with self.assertRaises(ValueError): fastpass.candidate(ORIGINAL + 'sorry\n', ('rfl',))

    def test_success(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d); proof, report=self.setup_repo(root)
            with patch('fastpass.check', return_value=(0,'passed')):
                self.assertEqual(fastpass.run(root,'demo',1,report),0)
            self.assertNotEqual(proof.read_text(),ORIGINAL)
            self.assertTrue(report.exists())

    def test_restore_on_failure(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d); proof, report=self.setup_repo(root)
            with patch('fastpass.check', return_value=(1,'failed')):
                self.assertEqual(fastpass.run(root,'demo',1,report),1)
            self.assertEqual(proof.read_text(),ORIGINAL)

    def test_restore_on_exception(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d); proof, report=self.setup_repo(root)
            with patch('fastpass.check', side_effect=KeyboardInterrupt):
                with self.assertRaises(KeyboardInterrupt): fastpass.run(root,'demo',1,report)
            self.assertEqual(proof.read_text(),ORIGINAL)

    def test_offline_lease(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d); proof, report=self.setup_repo(root)
            (root/'.oma/leases/demo').write_text('offline-123')
            with self.assertRaises(ValueError): fastpass.run(root,'demo',1,report)
            self.assertEqual(proof.read_text(),ORIGINAL)

if __name__ == '__main__': unittest.main()
