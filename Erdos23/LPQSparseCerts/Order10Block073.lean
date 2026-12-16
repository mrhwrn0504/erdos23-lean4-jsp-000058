module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1752 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4572,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (5, 9)],
  demands := [(1, 4), (2, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1752_valid : lpqSparseCertificateCheck lpqOrder10Cert1752 = true := by
  decide +kernel

def lpqOrder10Cert1753 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4573,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (5, 9)],
  demands := [(2, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1753_valid : lpqSparseCertificateCheck lpqOrder10Cert1753 = true := by
  decide +kernel

def lpqOrder10Cert1754 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4574,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8)],
  demands := [(0, 5), (1, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1754_valid : lpqSparseCertificateCheck lpqOrder10Cert1754 = true := by
  decide +kernel

def lpqOrder10Cert1755 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4575,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1755_valid : lpqSparseCertificateCheck lpqOrder10Cert1755 = true := by
  decide +kernel

def lpqOrder10Cert1756 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4576,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1756_valid : lpqSparseCertificateCheck lpqOrder10Cert1756 = true := by
  decide +kernel

def lpqOrder10Cert1757 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4579,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  demands := [(3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1757_valid : lpqSparseCertificateCheck lpqOrder10Cert1757 = true := by
  decide +kernel

def lpqOrder10Cert1758 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4584,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  demands := [(1, 5), (2, 3), (3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1758_valid : lpqSparseCertificateCheck lpqOrder10Cert1758 = true := by
  decide +kernel

def lpqOrder10Cert1759 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4585,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 5), (2, 3), (2, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(276, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1759_valid : lpqSparseCertificateCheck lpqOrder10Cert1759 = true := by
  decide +kernel

def lpqOrder10Cert1760 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4586,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (5, 9)],
  demands := [(1, 4), (1, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1760_valid : lpqSparseCertificateCheck lpqOrder10Cert1760 = true := by
  decide +kernel

def lpqOrder10Cert1761 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4587,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1761_valid : lpqSparseCertificateCheck lpqOrder10Cert1761 = true := by
  decide +kernel

def lpqOrder10Cert1762 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4588,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (5, 9)],
  demands := [(1, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1762_valid : lpqSparseCertificateCheck lpqOrder10Cert1762 = true := by
  decide +kernel

def lpqOrder10Cert1763 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4589,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 4), (1, 5), (2, 3), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1763_valid : lpqSparseCertificateCheck lpqOrder10Cert1763 = true := by
  decide +kernel

def lpqOrder10Cert1764 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4590,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 5), (2, 3), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1764_valid : lpqSparseCertificateCheck lpqOrder10Cert1764 = true := by
  decide +kernel

def lpqOrder10Cert1765 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4591,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(2, 3), (3, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1765_valid : lpqSparseCertificateCheck lpqOrder10Cert1765 = true := by
  decide +kernel

def lpqOrder10Cert1766 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4592,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1766_valid : lpqSparseCertificateCheck lpqOrder10Cert1766 = true := by
  decide +kernel

def lpqOrder10Cert1767 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4593,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1767_valid : lpqSparseCertificateCheck lpqOrder10Cert1767 = true := by
  decide +kernel

def lpqOrder10Cert1768 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4597,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(2, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1768_valid : lpqSparseCertificateCheck lpqOrder10Cert1768 = true := by
  decide +kernel

def lpqOrder10Cert1769 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4600,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(3, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1769_valid : lpqSparseCertificateCheck lpqOrder10Cert1769 = true := by
  decide +kernel

def lpqOrder10Cert1770 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4601,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1770_valid : lpqSparseCertificateCheck lpqOrder10Cert1770 = true := by
  decide +kernel

def lpqOrder10Cert1771 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4602,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 3), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1771_valid : lpqSparseCertificateCheck lpqOrder10Cert1771 = true := by
  decide +kernel

def lpqOrder10Cert1772 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4603,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1772_valid : lpqSparseCertificateCheck lpqOrder10Cert1772 = true := by
  decide +kernel

def lpqOrder10Cert1773 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4604,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1773_valid : lpqSparseCertificateCheck lpqOrder10Cert1773 = true := by
  decide +kernel

def lpqOrder10Cert1774 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4605,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1774_valid : lpqSparseCertificateCheck lpqOrder10Cert1774 = true := by
  decide +kernel

def lpqOrder10Cert1775 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4609,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1775_valid : lpqSparseCertificateCheck lpqOrder10Cert1775 = true := by
  decide +kernel

end Erdos23
