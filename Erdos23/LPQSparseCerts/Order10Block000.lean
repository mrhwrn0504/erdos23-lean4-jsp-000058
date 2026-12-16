module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0000 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9,
  edges := [(0, 9), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0000_valid : lpqSparseCertificateCheck lpqOrder10Cert0000 = true := by
  decide +kernel

def lpqOrder10Cert0001 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 23,
  edges := [(0, 8), (0, 9), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0001_valid : lpqSparseCertificateCheck lpqOrder10Cert0001 = true := by
  decide +kernel

def lpqOrder10Cert0002 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 39,
  edges := [(0, 8), (0, 9), (1, 8), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0002_valid : lpqSparseCertificateCheck lpqOrder10Cert0002 = true := by
  decide +kernel

def lpqOrder10Cert0003 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 40,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0003_valid : lpqSparseCertificateCheck lpqOrder10Cert0003 = true := by
  decide +kernel

def lpqOrder10Cert0004 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 45,
  edges := [(0, 8), (1, 8), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0004_valid : lpqSparseCertificateCheck lpqOrder10Cert0004 = true := by
  decide +kernel

def lpqOrder10Cert0005 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 61,
  edges := [(0, 8), (0, 9), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(131, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0005_valid : lpqSparseCertificateCheck lpqOrder10Cert0005 = true := by
  decide +kernel

def lpqOrder10Cert0006 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 62,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6), (2, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0006_valid : lpqSparseCertificateCheck lpqOrder10Cert0006 = true := by
  decide +kernel

def lpqOrder10Cert0007 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 63,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0007_valid : lpqSparseCertificateCheck lpqOrder10Cert0007 = true := by
  decide +kernel

def lpqOrder10Cert0008 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 66,
  edges := [(0, 8), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0008_valid : lpqSparseCertificateCheck lpqOrder10Cert0008 = true := by
  decide +kernel

def lpqOrder10Cert0009 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 78,
  edges := [(0, 8), (0, 9), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(1, 4), (1, 5), (1, 6), (1, 7), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(135, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0009_valid : lpqSparseCertificateCheck lpqOrder10Cert0009 = true := by
  decide +kernel

def lpqOrder10Cert0010 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 79,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(6, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0010_valid : lpqSparseCertificateCheck lpqOrder10Cert0010 = true := by
  decide +kernel

def lpqOrder10Cert0011 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 80,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(3, 4), (3, 5), (3, 6), (3, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0011_valid : lpqSparseCertificateCheck lpqOrder10Cert0011 = true := by
  decide +kernel

def lpqOrder10Cert0012 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 81,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0012_valid : lpqSparseCertificateCheck lpqOrder10Cert0012 = true := by
  decide +kernel

def lpqOrder10Cert0013 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 82,
  edges := [(0, 8), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0013_valid : lpqSparseCertificateCheck lpqOrder10Cert0013 = true := by
  decide +kernel

def lpqOrder10Cert0014 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 89,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (3, 8), (4, 8), (5, 9), (6, 9), (7, 9)],
  demands := [(2, 5), (2, 6), (2, 7), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(142, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0014_valid : lpqSparseCertificateCheck lpqOrder10Cert0014 = true := by
  decide +kernel

def lpqOrder10Cert0015 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 90,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9), (7, 9)],
  demands := [(3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0015_valid : lpqSparseCertificateCheck lpqOrder10Cert0015 = true := by
  decide +kernel

def lpqOrder10Cert0016 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 91,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9), (7, 9)],
  demands := [(4, 5), (4, 6), (4, 7)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0016_valid : lpqSparseCertificateCheck lpqOrder10Cert0016 = true := by
  decide +kernel

def lpqOrder10Cert0017 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 92,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0017_valid : lpqSparseCertificateCheck lpqOrder10Cert0017 = true := by
  decide +kernel

def lpqOrder10Cert0018 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 96,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8), (6, 9), (7, 9)],
  demands := [(4, 6), (4, 7), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0018_valid : lpqSparseCertificateCheck lpqOrder10Cert0018 = true := by
  decide +kernel

def lpqOrder10Cert0019 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 97,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9), (7, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0019_valid : lpqSparseCertificateCheck lpqOrder10Cert0019 = true := by
  decide +kernel

def lpqOrder10Cert0020 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 98,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0020_valid : lpqSparseCertificateCheck lpqOrder10Cert0020 = true := by
  decide +kernel

def lpqOrder10Cert0021 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 100,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0021_valid : lpqSparseCertificateCheck lpqOrder10Cert0021 = true := by
  decide +kernel

def lpqOrder10Cert0022 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 101,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0022_valid : lpqSparseCertificateCheck lpqOrder10Cert0022 = true := by
  decide +kernel

def lpqOrder10Cert0023 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 102,
  edges := [(0, 8), (0, 9), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0023_valid : lpqSparseCertificateCheck lpqOrder10Cert0023 = true := by
  decide +kernel

end Erdos23
