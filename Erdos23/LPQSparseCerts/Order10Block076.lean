module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1824 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4668,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1824_valid : lpqSparseCertificateCheck lpqOrder10Cert1824 = true := by
  decide +kernel

def lpqOrder10Cert1825 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4669,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(2, 4), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1825_valid : lpqSparseCertificateCheck lpqOrder10Cert1825 = true := by
  decide +kernel

def lpqOrder10Cert1826 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4670,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1826_valid : lpqSparseCertificateCheck lpqOrder10Cert1826 = true := by
  decide +kernel

def lpqOrder10Cert1827 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4671,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 7), (6, 8), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1827_valid : lpqSparseCertificateCheck lpqOrder10Cert1827 = true := by
  decide +kernel

def lpqOrder10Cert1828 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4673,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  demands := [(3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1828_valid : lpqSparseCertificateCheck lpqOrder10Cert1828 = true := by
  decide +kernel

def lpqOrder10Cert1829 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4674,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(3, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1829_valid : lpqSparseCertificateCheck lpqOrder10Cert1829 = true := by
  decide +kernel

def lpqOrder10Cert1830 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4675,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1830_valid : lpqSparseCertificateCheck lpqOrder10Cert1830 = true := by
  decide +kernel

def lpqOrder10Cert1831 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4676,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1831_valid : lpqSparseCertificateCheck lpqOrder10Cert1831 = true := by
  decide +kernel

def lpqOrder10Cert1832 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4679,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1832_valid : lpqSparseCertificateCheck lpqOrder10Cert1832 = true := by
  decide +kernel

def lpqOrder10Cert1833 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4680,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1833_valid : lpqSparseCertificateCheck lpqOrder10Cert1833 = true := by
  decide +kernel

def lpqOrder10Cert1834 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4681,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1834_valid : lpqSparseCertificateCheck lpqOrder10Cert1834 = true := by
  decide +kernel

def lpqOrder10Cert1835 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4682,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1835_valid : lpqSparseCertificateCheck lpqOrder10Cert1835 = true := by
  decide +kernel

def lpqOrder10Cert1836 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4683,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1836_valid : lpqSparseCertificateCheck lpqOrder10Cert1836 = true := by
  decide +kernel

def lpqOrder10Cert1837 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4684,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1837_valid : lpqSparseCertificateCheck lpqOrder10Cert1837 = true := by
  decide +kernel

def lpqOrder10Cert1838 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4685,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1838_valid : lpqSparseCertificateCheck lpqOrder10Cert1838 = true := by
  decide +kernel

def lpqOrder10Cert1839 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4686,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 4), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1839_valid : lpqSparseCertificateCheck lpqOrder10Cert1839 = true := by
  decide +kernel

def lpqOrder10Cert1840 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4687,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1840_valid : lpqSparseCertificateCheck lpqOrder10Cert1840 = true := by
  decide +kernel

def lpqOrder10Cert1841 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4688,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1841_valid : lpqSparseCertificateCheck lpqOrder10Cert1841 = true := by
  decide +kernel

def lpqOrder10Cert1842 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4689,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1842_valid : lpqSparseCertificateCheck lpqOrder10Cert1842 = true := by
  decide +kernel

def lpqOrder10Cert1843 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4695,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(276, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1843_valid : lpqSparseCertificateCheck lpqOrder10Cert1843 = true := by
  decide +kernel

def lpqOrder10Cert1844 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4696,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 4), (1, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1844_valid : lpqSparseCertificateCheck lpqOrder10Cert1844 = true := by
  decide +kernel

def lpqOrder10Cert1845 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4697,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1845_valid : lpqSparseCertificateCheck lpqOrder10Cert1845 = true := by
  decide +kernel

def lpqOrder10Cert1846 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4698,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 4), (1, 5), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1846_valid : lpqSparseCertificateCheck lpqOrder10Cert1846 = true := by
  decide +kernel

def lpqOrder10Cert1847 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4699,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(2, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1847_valid : lpqSparseCertificateCheck lpqOrder10Cert1847 = true := by
  decide +kernel

end Erdos23
