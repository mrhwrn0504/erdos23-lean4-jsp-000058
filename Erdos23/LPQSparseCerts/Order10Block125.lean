module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3000 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8685,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 6), (3, 8), (4, 7), (4, 9)],
  demands := [(2, 4), (3, 4), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3000_valid : lpqSparseCertificateCheck lpqOrder10Cert3000 = true := by
  decide +kernel

def lpqOrder10Cert3001 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8686,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 6), (3, 8), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3001_valid : lpqSparseCertificateCheck lpqOrder10Cert3001 = true := by
  decide +kernel

def lpqOrder10Cert3002 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8687,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3002_valid : lpqSparseCertificateCheck lpqOrder10Cert3002 = true := by
  decide +kernel

def lpqOrder10Cert3003 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8693,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3003_valid : lpqSparseCertificateCheck lpqOrder10Cert3003 = true := by
  decide +kernel

def lpqOrder10Cert3004 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8694,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7)],
  demands := [(0, 4), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3004_valid : lpqSparseCertificateCheck lpqOrder10Cert3004 = true := by
  decide +kernel

def lpqOrder10Cert3005 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8695,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3005_valid : lpqSparseCertificateCheck lpqOrder10Cert3005 = true := by
  decide +kernel

def lpqOrder10Cert3006 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8734,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8)],
  demands := [(1, 7), (2, 7), (3, 9), (4, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(220, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3006_valid : lpqSparseCertificateCheck lpqOrder10Cert3006 = true := by
  decide +kernel

def lpqOrder10Cert3007 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8735,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(3, 7), (4, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3007_valid : lpqSparseCertificateCheck lpqOrder10Cert3007 = true := by
  decide +kernel

def lpqOrder10Cert3008 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8736,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3008_valid : lpqSparseCertificateCheck lpqOrder10Cert3008 = true := by
  decide +kernel

def lpqOrder10Cert3009 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8737,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 8)],
  demands := [(1, 9), (2, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3009_valid : lpqSparseCertificateCheck lpqOrder10Cert3009 = true := by
  decide +kernel

def lpqOrder10Cert3010 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8738,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3010_valid : lpqSparseCertificateCheck lpqOrder10Cert3010 = true := by
  decide +kernel

def lpqOrder10Cert3011 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8749,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3011_valid : lpqSparseCertificateCheck lpqOrder10Cert3011 = true := by
  decide +kernel

def lpqOrder10Cert3012 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8751,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3012_valid : lpqSparseCertificateCheck lpqOrder10Cert3012 = true := by
  decide +kernel

def lpqOrder10Cert3013 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8752,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  demands := [(1, 4), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3013_valid : lpqSparseCertificateCheck lpqOrder10Cert3013 = true := by
  decide +kernel

def lpqOrder10Cert3014 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8753,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3014_valid : lpqSparseCertificateCheck lpqOrder10Cert3014 = true := by
  decide +kernel

def lpqOrder10Cert3015 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8757,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3015_valid : lpqSparseCertificateCheck lpqOrder10Cert3015 = true := by
  decide +kernel

def lpqOrder10Cert3016 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8758,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3016_valid : lpqSparseCertificateCheck lpqOrder10Cert3016 = true := by
  decide +kernel

def lpqOrder10Cert3017 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8759,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (6, 9)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3017_valid : lpqSparseCertificateCheck lpqOrder10Cert3017 = true := by
  decide +kernel

def lpqOrder10Cert3018 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8761,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 9), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (6, 8), (7, 8), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3018_valid : lpqSparseCertificateCheck lpqOrder10Cert3018 = true := by
  decide +kernel

def lpqOrder10Cert3019 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8762,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3019_valid : lpqSparseCertificateCheck lpqOrder10Cert3019 = true := by
  decide +kernel

def lpqOrder10Cert3020 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8764,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3020_valid : lpqSparseCertificateCheck lpqOrder10Cert3020 = true := by
  decide +kernel

def lpqOrder10Cert3021 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8765,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(2, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3021_valid : lpqSparseCertificateCheck lpqOrder10Cert3021 = true := by
  decide +kernel

def lpqOrder10Cert3022 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8766,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(2, 3), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3022_valid : lpqSparseCertificateCheck lpqOrder10Cert3022 = true := by
  decide +kernel

def lpqOrder10Cert3023 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8767,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3023_valid : lpqSparseCertificateCheck lpqOrder10Cert3023 = true := by
  decide +kernel

end Erdos23
