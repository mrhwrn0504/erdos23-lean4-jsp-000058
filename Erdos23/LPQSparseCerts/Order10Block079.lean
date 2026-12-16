module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1896 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4760,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 5), (2, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1896_valid : lpqSparseCertificateCheck lpqOrder10Cert1896 = true := by
  decide +kernel

def lpqOrder10Cert1897 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4761,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1897_valid : lpqSparseCertificateCheck lpqOrder10Cert1897 = true := by
  decide +kernel

def lpqOrder10Cert1898 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4762,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1898_valid : lpqSparseCertificateCheck lpqOrder10Cert1898 = true := by
  decide +kernel

def lpqOrder10Cert1899 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4763,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1899_valid : lpqSparseCertificateCheck lpqOrder10Cert1899 = true := by
  decide +kernel

def lpqOrder10Cert1900 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4766,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1900_valid : lpqSparseCertificateCheck lpqOrder10Cert1900 = true := by
  decide +kernel

def lpqOrder10Cert1901 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4767,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  demands := [(1, 4), (2, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1901_valid : lpqSparseCertificateCheck lpqOrder10Cert1901 = true := by
  decide +kernel

def lpqOrder10Cert1902 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4768,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1902_valid : lpqSparseCertificateCheck lpqOrder10Cert1902 = true := by
  decide +kernel

def lpqOrder10Cert1903 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4769,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1903_valid : lpqSparseCertificateCheck lpqOrder10Cert1903 = true := by
  decide +kernel

def lpqOrder10Cert1904 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4770,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1904_valid : lpqSparseCertificateCheck lpqOrder10Cert1904 = true := by
  decide +kernel

def lpqOrder10Cert1905 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4771,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1905_valid : lpqSparseCertificateCheck lpqOrder10Cert1905 = true := by
  decide +kernel

def lpqOrder10Cert1906 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4772,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1906_valid : lpqSparseCertificateCheck lpqOrder10Cert1906 = true := by
  decide +kernel

def lpqOrder10Cert1907 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4773,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1907_valid : lpqSparseCertificateCheck lpqOrder10Cert1907 = true := by
  decide +kernel

def lpqOrder10Cert1908 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4774,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1908_valid : lpqSparseCertificateCheck lpqOrder10Cert1908 = true := by
  decide +kernel

def lpqOrder10Cert1909 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4782,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(2, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1909_valid : lpqSparseCertificateCheck lpqOrder10Cert1909 = true := by
  decide +kernel

def lpqOrder10Cert1910 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4783,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1910_valid : lpqSparseCertificateCheck lpqOrder10Cert1910 = true := by
  decide +kernel

def lpqOrder10Cert1911 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4784,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(2, 4), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1911_valid : lpqSparseCertificateCheck lpqOrder10Cert1911 = true := by
  decide +kernel

def lpqOrder10Cert1912 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4785,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1912_valid : lpqSparseCertificateCheck lpqOrder10Cert1912 = true := by
  decide +kernel

def lpqOrder10Cert1913 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4786,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1913_valid : lpqSparseCertificateCheck lpqOrder10Cert1913 = true := by
  decide +kernel

def lpqOrder10Cert1914 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4788,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(2, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1914_valid : lpqSparseCertificateCheck lpqOrder10Cert1914 = true := by
  decide +kernel

def lpqOrder10Cert1915 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4789,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1915_valid : lpqSparseCertificateCheck lpqOrder10Cert1915 = true := by
  decide +kernel

def lpqOrder10Cert1916 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4790,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1916_valid : lpqSparseCertificateCheck lpqOrder10Cert1916 = true := by
  decide +kernel

def lpqOrder10Cert1917 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4791,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1917_valid : lpqSparseCertificateCheck lpqOrder10Cert1917 = true := by
  decide +kernel

def lpqOrder10Cert1918 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4795,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(0, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1918_valid : lpqSparseCertificateCheck lpqOrder10Cert1918 = true := by
  decide +kernel

def lpqOrder10Cert1919 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4796,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1919_valid : lpqSparseCertificateCheck lpqOrder10Cert1919 = true := by
  decide +kernel

end Erdos23
