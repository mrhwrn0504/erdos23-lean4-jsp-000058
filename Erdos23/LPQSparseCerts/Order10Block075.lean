module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1800 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4640,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1800_valid : lpqSparseCertificateCheck lpqOrder10Cert1800 = true := by
  decide +kernel

def lpqOrder10Cert1801 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4641,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1801_valid : lpqSparseCertificateCheck lpqOrder10Cert1801 = true := by
  decide +kernel

def lpqOrder10Cert1802 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4642,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1802_valid : lpqSparseCertificateCheck lpqOrder10Cert1802 = true := by
  decide +kernel

def lpqOrder10Cert1803 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4643,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1803_valid : lpqSparseCertificateCheck lpqOrder10Cert1803 = true := by
  decide +kernel

def lpqOrder10Cert1804 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4644,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1804_valid : lpqSparseCertificateCheck lpqOrder10Cert1804 = true := by
  decide +kernel

def lpqOrder10Cert1805 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4645,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1805_valid : lpqSparseCertificateCheck lpqOrder10Cert1805 = true := by
  decide +kernel

def lpqOrder10Cert1806 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4646,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1806_valid : lpqSparseCertificateCheck lpqOrder10Cert1806 = true := by
  decide +kernel

def lpqOrder10Cert1807 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4648,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1807_valid : lpqSparseCertificateCheck lpqOrder10Cert1807 = true := by
  decide +kernel

def lpqOrder10Cert1808 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4649,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1808_valid : lpqSparseCertificateCheck lpqOrder10Cert1808 = true := by
  decide +kernel

def lpqOrder10Cert1809 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4650,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1809_valid : lpqSparseCertificateCheck lpqOrder10Cert1809 = true := by
  decide +kernel

def lpqOrder10Cert1810 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4651,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1810_valid : lpqSparseCertificateCheck lpqOrder10Cert1810 = true := by
  decide +kernel

def lpqOrder10Cert1811 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4652,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1811_valid : lpqSparseCertificateCheck lpqOrder10Cert1811 = true := by
  decide +kernel

def lpqOrder10Cert1812 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4653,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1812_valid : lpqSparseCertificateCheck lpqOrder10Cert1812 = true := by
  decide +kernel

def lpqOrder10Cert1813 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4654,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 4), (1, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1813_valid : lpqSparseCertificateCheck lpqOrder10Cert1813 = true := by
  decide +kernel

def lpqOrder10Cert1814 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4655,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1814_valid : lpqSparseCertificateCheck lpqOrder10Cert1814 = true := by
  decide +kernel

def lpqOrder10Cert1815 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4656,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1815_valid : lpqSparseCertificateCheck lpqOrder10Cert1815 = true := by
  decide +kernel

def lpqOrder10Cert1816 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4657,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1816_valid : lpqSparseCertificateCheck lpqOrder10Cert1816 = true := by
  decide +kernel

def lpqOrder10Cert1817 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4658,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1817_valid : lpqSparseCertificateCheck lpqOrder10Cert1817 = true := by
  decide +kernel

def lpqOrder10Cert1818 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4659,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1818_valid : lpqSparseCertificateCheck lpqOrder10Cert1818 = true := by
  decide +kernel

def lpqOrder10Cert1819 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4661,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1819_valid : lpqSparseCertificateCheck lpqOrder10Cert1819 = true := by
  decide +kernel

def lpqOrder10Cert1820 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4662,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1820_valid : lpqSparseCertificateCheck lpqOrder10Cert1820 = true := by
  decide +kernel

def lpqOrder10Cert1821 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4663,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1821_valid : lpqSparseCertificateCheck lpqOrder10Cert1821 = true := by
  decide +kernel

def lpqOrder10Cert1822 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4664,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1822_valid : lpqSparseCertificateCheck lpqOrder10Cert1822 = true := by
  decide +kernel

def lpqOrder10Cert1823 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4665,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1823_valid : lpqSparseCertificateCheck lpqOrder10Cert1823 = true := by
  decide +kernel

end Erdos23
