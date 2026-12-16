module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK8Cert0000 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 7,
  edges := [(0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0000_valid : lpqSparseCertificateCheck lpqK8Cert0000 = true := by
  decide +kernel

def lpqK8Cert0001 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 17,
  edges := [(0, 6), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0001_valid : lpqSparseCertificateCheck lpqK8Cert0001 = true := by
  decide +kernel

def lpqK8Cert0002 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 28,
  edges := [(0, 5), (1, 7), (2, 7), (3, 7), (4, 7), (5, 6), (6, 7)],
  demands := [(0, 1), (0, 2), (0, 3), (0, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(79, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0002_valid : lpqSparseCertificateCheck lpqK8Cert0002 = true := by
  decide +kernel

def lpqK8Cert0003 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 29,
  edges := [(0, 7), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0003_valid : lpqSparseCertificateCheck lpqK8Cert0003 = true := by
  decide +kernel

def lpqK8Cert0004 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 32,
  edges := [(0, 6), (1, 6), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0004_valid : lpqSparseCertificateCheck lpqK8Cert0004 = true := by
  decide +kernel

def lpqK8Cert0005 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 40,
  edges := [(0, 6), (1, 6), (2, 7), (3, 7), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(78, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0005_valid : lpqSparseCertificateCheck lpqK8Cert0005 = true := by
  decide +kernel

def lpqK8Cert0006 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 41,
  edges := [(0, 6), (1, 7), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 1), (0, 2), (0, 3)],
  weights := [25, 25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0006_valid : lpqSparseCertificateCheck lpqK8Cert0006 = true := by
  decide +kernel

def lpqK8Cert0007 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 42,
  edges := [(0, 7), (1, 7), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0007_valid : lpqSparseCertificateCheck lpqK8Cert0007 = true := by
  decide +kernel

def lpqK8Cert0008 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 43,
  edges := [(0, 6), (1, 6), (2, 6), (3, 7), (4, 7), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0008_valid : lpqSparseCertificateCheck lpqK8Cert0008 = true := by
  decide +kernel

def lpqK8Cert0009 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 47,
  edges := [(0, 6), (1, 6), (2, 7), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 2), (0, 3), (1, 2), (1, 3)],
  weights := [25, 25, 25, 25],
  dualCuts := [(6, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0009_valid : lpqSparseCertificateCheck lpqK8Cert0009 = true := by
  decide +kernel

def lpqK8Cert0010 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 48,
  edges := [(0, 6), (1, 7), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 1), (0, 2)],
  weights := [25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0010_valid : lpqSparseCertificateCheck lpqK8Cert0010 = true := by
  decide +kernel

def lpqK8Cert0011 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 49,
  edges := [(0, 7), (1, 7), (2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0011_valid : lpqSparseCertificateCheck lpqK8Cert0011 = true := by
  decide +kernel

def lpqK8Cert0012 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 51,
  edges := [(0, 6), (1, 7), (2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0012_valid : lpqSparseCertificateCheck lpqK8Cert0012 = true := by
  decide +kernel

def lpqK8Cert0013 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 52,
  edges := [(0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0013_valid : lpqSparseCertificateCheck lpqK8Cert0013 = true := by
  decide +kernel

def lpqK8Cert0014 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 53,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0014_valid : lpqSparseCertificateCheck lpqK8Cert0014 = true := by
  decide +kernel

def lpqK8Cert0015 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 62,
  edges := [(0, 5), (1, 6), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0015_valid : lpqSparseCertificateCheck lpqK8Cert0015 = true := by
  decide +kernel

def lpqK8Cert0016 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 70,
  edges := [(0, 5), (1, 6), (2, 7), (3, 7), (4, 7), (5, 6), (6, 7)],
  demands := [(0, 2), (0, 3), (0, 4)],
  weights := [25, 25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0016_valid : lpqSparseCertificateCheck lpqK8Cert0016 = true := by
  decide +kernel

def lpqK8Cert0017 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 71,
  edges := [(0, 4), (1, 7), (2, 7), (3, 7), (4, 5), (5, 6), (6, 7)],
  demands := [(0, 7), (1, 4), (2, 4), (3, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(71, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0017_valid : lpqSparseCertificateCheck lpqK8Cert0017 = true := by
  decide +kernel

def lpqK8Cert0018 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 72,
  edges := [(0, 6), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0018_valid : lpqSparseCertificateCheck lpqK8Cert0018 = true := by
  decide +kernel

def lpqK8Cert0019 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 86,
  edges := [(0, 4), (1, 5), (2, 7), (3, 7), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 2), (0, 3), (0, 5), (1, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(87, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0019_valid : lpqSparseCertificateCheck lpqK8Cert0019 = true := by
  decide +kernel

def lpqK8Cert0020 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 88,
  edges := [(0, 3), (1, 7), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0020_valid : lpqSparseCertificateCheck lpqK8Cert0020 = true := by
  decide +kernel

def lpqK8Cert0021 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 90,
  edges := [(0, 5), (1, 6), (2, 6), (3, 7), (4, 7), (5, 7), (6, 7)],
  demands := [(0, 1), (0, 2)],
  weights := [25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0021_valid : lpqSparseCertificateCheck lpqK8Cert0021 = true := by
  decide +kernel

def lpqK8Cert0022 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 94,
  edges := [(0, 5), (1, 6), (2, 7), (3, 7), (4, 5), (4, 7), (5, 6), (6, 7)],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0022_valid : lpqSparseCertificateCheck lpqK8Cert0022 = true := by
  decide +kernel

def lpqK8Cert0023 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 96,
  edges := [(0, 3), (1, 7), (2, 7), (3, 6), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 7), (1, 3), (2, 3)],
  weights := [25, 25, 25],
  dualCuts := [(123, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0023_valid : lpqSparseCertificateCheck lpqK8Cert0023 = true := by
  decide +kernel

end Erdos23
