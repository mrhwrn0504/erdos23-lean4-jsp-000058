module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0000 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 8,
  edges := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0000_valid : lpqSparseCertificateCheck lpqK7Order9Cert0000 = true := by
  decide +kernel

def lpqK7Order9Cert0001 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 20,
  edges := [(0, 2), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0001_valid : lpqSparseCertificateCheck lpqK7Order9Cert0001 = true := by
  decide +kernel

def lpqK7Order9Cert0002 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 33,
  edges := [(0, 3), (1, 2), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3)],
  demands := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(249, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0002_valid : lpqSparseCertificateCheck lpqK7Order9Cert0002 = true := by
  decide +kernel

def lpqK7Order9Cert0003 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 34,
  edges := [(0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0003_valid : lpqSparseCertificateCheck lpqK7Order9Cert0003 = true := by
  decide +kernel

def lpqK7Order9Cert0004 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 38,
  edges := [(0, 1), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0004_valid : lpqSparseCertificateCheck lpqK7Order9Cert0004 = true := by
  decide +kernel

def lpqK7Order9Cert0005 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 50,
  edges := [(0, 2), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4)],
  demands := [(3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(13, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0005_valid : lpqSparseCertificateCheck lpqK7Order9Cert0005 = true := by
  decide +kernel

def lpqK7Order9Cert0006 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 51,
  edges := [(0, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4)],
  demands := [(0, 5), (0, 6), (0, 7), (0, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0006_valid : lpqSparseCertificateCheck lpqK7Order9Cert0006 = true := by
  decide +kernel

def lpqK7Order9Cert0007 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 52,
  edges := [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0007_valid : lpqSparseCertificateCheck lpqK7Order9Cert0007 = true := by
  decide +kernel

def lpqK7Order9Cert0008 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 54,
  edges := [(0, 1), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0008_valid : lpqSparseCertificateCheck lpqK7Order9Cert0008 = true := by
  decide +kernel

def lpqK7Order9Cert0009 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 61,
  edges := [(0, 2), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 5)],
  demands := [(3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(29, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0009_valid : lpqSparseCertificateCheck lpqK7Order9Cert0009 = true := by
  decide +kernel

def lpqK7Order9Cert0010 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 62,
  edges := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 5)],
  demands := [(2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(6, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0010_valid : lpqSparseCertificateCheck lpqK7Order9Cert0010 = true := by
  decide +kernel

def lpqK7Order9Cert0011 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 63,
  edges := [(0, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8)],
  demands := [(0, 3), (0, 4), (0, 5)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0011_valid : lpqSparseCertificateCheck lpqK7Order9Cert0011 = true := by
  decide +kernel

def lpqK7Order9Cert0012 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 64,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0012_valid : lpqSparseCertificateCheck lpqK7Order9Cert0012 = true := by
  decide +kernel

def lpqK7Order9Cert0013 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 68,
  edges := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 6), (1, 7), (1, 8)],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(6, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0013_valid : lpqSparseCertificateCheck lpqK7Order9Cert0013 = true := by
  decide +kernel

def lpqK7Order9Cert0014 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 69,
  edges := [(0, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 6), (2, 7), (2, 8)],
  demands := [(0, 3), (0, 4)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0014_valid : lpqSparseCertificateCheck lpqK7Order9Cert0014 = true := by
  decide +kernel

def lpqK7Order9Cert0015 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 70,
  edges := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0015_valid : lpqSparseCertificateCheck lpqK7Order9Cert0015 = true := by
  decide +kernel

def lpqK7Order9Cert0016 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 72,
  edges := [(0, 3), (1, 2), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0016_valid : lpqSparseCertificateCheck lpqK7Order9Cert0016 = true := by
  decide +kernel

def lpqK7Order9Cert0017 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 73,
  edges := [(0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0017_valid : lpqSparseCertificateCheck lpqK7Order9Cert0017 = true := by
  decide +kernel

def lpqK7Order9Cert0018 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 74,
  edges := [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0018_valid : lpqSparseCertificateCheck lpqK7Order9Cert0018 = true := by
  decide +kernel

def lpqK7Order9Cert0019 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 87,
  edges := [(0, 3), (1, 2), (2, 4), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0019_valid : lpqSparseCertificateCheck lpqK7Order9Cert0019 = true := by
  decide +kernel

def lpqK7Order9Cert0020 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 96,
  edges := [(0, 4), (1, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4)],
  demands := [(1, 5), (1, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0020_valid : lpqSparseCertificateCheck lpqK7Order9Cert0020 = true := by
  decide +kernel

def lpqK7Order9Cert0021 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 97,
  edges := [(0, 4), (1, 3), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4)],
  demands := [(0, 1), (4, 5), (4, 6), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(241, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0021_valid : lpqSparseCertificateCheck lpqK7Order9Cert0021 = true := by
  decide +kernel

def lpqK7Order9Cert0022 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 98,
  edges := [(0, 4), (1, 2), (1, 4), (2, 3), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0022_valid : lpqSparseCertificateCheck lpqK7Order9Cert0022 = true := by
  decide +kernel

def lpqK7Order9Cert0023 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 120,
  edges := [(0, 4), (1, 3), (2, 4), (2, 5), (3, 5), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 3), (0, 6), (0, 7), (0, 8), (1, 4)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(245, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0023_valid : lpqSparseCertificateCheck lpqK7Order9Cert0023 = true := by
  decide +kernel

end Erdos23
