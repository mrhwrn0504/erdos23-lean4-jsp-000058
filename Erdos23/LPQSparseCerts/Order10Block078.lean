module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1872 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4733,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1872_valid : lpqSparseCertificateCheck lpqOrder10Cert1872 = true := by
  decide +kernel

def lpqOrder10Cert1873 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4734,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1873_valid : lpqSparseCertificateCheck lpqOrder10Cert1873 = true := by
  decide +kernel

def lpqOrder10Cert1874 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4737,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (5, 9)],
  demands := [(0, 5), (1, 4), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1874_valid : lpqSparseCertificateCheck lpqOrder10Cert1874 = true := by
  decide +kernel

def lpqOrder10Cert1875 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4738,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7), (4, 9), (5, 9)],
  demands := [(0, 5), (2, 4), (2, 5), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1875_valid : lpqSparseCertificateCheck lpqOrder10Cert1875 = true := by
  decide +kernel

def lpqOrder10Cert1876 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4739,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(0, 5), (2, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1876_valid : lpqSparseCertificateCheck lpqOrder10Cert1876 = true := by
  decide +kernel

def lpqOrder10Cert1877 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4740,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(0, 5), (2, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1877_valid : lpqSparseCertificateCheck lpqOrder10Cert1877 = true := by
  decide +kernel

def lpqOrder10Cert1878 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4741,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 5), (1, 4), (2, 3)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1878_valid : lpqSparseCertificateCheck lpqOrder10Cert1878 = true := by
  decide +kernel

def lpqOrder10Cert1879 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4742,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 4), (2, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1879_valid : lpqSparseCertificateCheck lpqOrder10Cert1879 = true := by
  decide +kernel

def lpqOrder10Cert1880 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4743,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1880_valid : lpqSparseCertificateCheck lpqOrder10Cert1880 = true := by
  decide +kernel

def lpqOrder10Cert1881 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4744,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1881_valid : lpqSparseCertificateCheck lpqOrder10Cert1881 = true := by
  decide +kernel

def lpqOrder10Cert1882 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4745,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(2, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1882_valid : lpqSparseCertificateCheck lpqOrder10Cert1882 = true := by
  decide +kernel

def lpqOrder10Cert1883 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4746,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(2, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1883_valid : lpqSparseCertificateCheck lpqOrder10Cert1883 = true := by
  decide +kernel

def lpqOrder10Cert1884 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4747,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  demands := [(1, 4), (2, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1884_valid : lpqSparseCertificateCheck lpqOrder10Cert1884 = true := by
  decide +kernel

def lpqOrder10Cert1885 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4748,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  demands := [(1, 4), (2, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1885_valid : lpqSparseCertificateCheck lpqOrder10Cert1885 = true := by
  decide +kernel

def lpqOrder10Cert1886 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4749,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1886_valid : lpqSparseCertificateCheck lpqOrder10Cert1886 = true := by
  decide +kernel

def lpqOrder10Cert1887 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4750,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1887_valid : lpqSparseCertificateCheck lpqOrder10Cert1887 = true := by
  decide +kernel

def lpqOrder10Cert1888 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4751,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1888_valid : lpqSparseCertificateCheck lpqOrder10Cert1888 = true := by
  decide +kernel

def lpqOrder10Cert1889 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4752,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1889_valid : lpqSparseCertificateCheck lpqOrder10Cert1889 = true := by
  decide +kernel

def lpqOrder10Cert1890 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4754,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(0, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1890_valid : lpqSparseCertificateCheck lpqOrder10Cert1890 = true := by
  decide +kernel

def lpqOrder10Cert1891 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4755,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(0, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1891_valid : lpqSparseCertificateCheck lpqOrder10Cert1891 = true := by
  decide +kernel

def lpqOrder10Cert1892 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4756,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  demands := [(0, 5), (1, 4), (2, 4), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1892_valid : lpqSparseCertificateCheck lpqOrder10Cert1892 = true := by
  decide +kernel

def lpqOrder10Cert1893 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4757,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  demands := [(1, 4), (2, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1893_valid : lpqSparseCertificateCheck lpqOrder10Cert1893 = true := by
  decide +kernel

def lpqOrder10Cert1894 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4758,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1894_valid : lpqSparseCertificateCheck lpqOrder10Cert1894 = true := by
  decide +kernel

def lpqOrder10Cert1895 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4759,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1895_valid : lpqSparseCertificateCheck lpqOrder10Cert1895 = true := by
  decide +kernel

end Erdos23
