module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0720 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1872,
  edges := [(0, 7), (0, 8), (1, 4), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (3, 4), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0720_valid : lpqSparseCertificateCheck lpqK7Order9Cert0720 = true := by
  decide +kernel

def lpqK7Order9Cert0721 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1873,
  edges := [(0, 4), (0, 5), (1, 2), (1, 3), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0721_valid : lpqSparseCertificateCheck lpqK7Order9Cert0721 = true := by
  decide +kernel

def lpqK7Order9Cert0722 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1878,
  edges := [(0, 4), (0, 7), (0, 8), (1, 3), (1, 7), (1, 8), (2, 3), (2, 4), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0722_valid : lpqSparseCertificateCheck lpqK7Order9Cert0722 = true := by
  decide +kernel

def lpqK7Order9Cert0723 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1879,
  edges := [(0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 8), (3, 4), (3, 6), (3, 7), (4, 5), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0723_valid : lpqSparseCertificateCheck lpqK7Order9Cert0723 = true := by
  decide +kernel

def lpqK7Order9Cert0724 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1880,
  edges := [(0, 4), (0, 7), (0, 8), (1, 3), (1, 4), (2, 3), (2, 4), (2, 7), (2, 8), (3, 5), (3, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0724_valid : lpqSparseCertificateCheck lpqK7Order9Cert0724 = true := by
  decide +kernel

def lpqK7Order9Cert0725 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1881,
  edges := [(0, 4), (0, 7), (0, 8), (1, 3), (1, 7), (1, 8), (2, 3), (2, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0725_valid : lpqSparseCertificateCheck lpqK7Order9Cert0725 = true := by
  decide +kernel

def lpqK7Order9Cert0726 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1886,
  edges := [(0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 5), (2, 6), (2, 8), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0726_valid : lpqSparseCertificateCheck lpqK7Order9Cert0726 = true := by
  decide +kernel

def lpqK7Order9Cert0727 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1890,
  edges := [(0, 5), (0, 7), (0, 8), (1, 4), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 6), (4, 6), (5, 6)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0727_valid : lpqSparseCertificateCheck lpqK7Order9Cert0727 = true := by
  decide +kernel

def lpqK7Order9Cert0728 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1892,
  edges := [(0, 6), (0, 8), (1, 5), (1, 8), (2, 4), (2, 8), (3, 4), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7), (7, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0728_valid : lpqSparseCertificateCheck lpqK7Order9Cert0728 = true := by
  decide +kernel

def lpqK7Order9Cert0729 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1896,
  edges := [(0, 7), (0, 8), (1, 5), (1, 8), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (3, 7), (4, 6), (5, 6), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0729_valid : lpqSparseCertificateCheck lpqK7Order9Cert0729 = true := by
  decide +kernel

end Erdos23
