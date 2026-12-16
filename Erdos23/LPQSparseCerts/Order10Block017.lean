module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0408 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1145,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7), (7, 8)],
  weights := [25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0408_valid : lpqSparseCertificateCheck lpqOrder10Cert0408 = true := by
  decide +kernel

def lpqOrder10Cert0409 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1149,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0409_valid : lpqSparseCertificateCheck lpqOrder10Cert0409 = true := by
  decide +kernel

def lpqOrder10Cert0410 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1162,
  edges := [(0, 6), (0, 7), (1, 7), (1, 9), (2, 8), (3, 8), (4, 8), (5, 9), (8, 9)],
  demands := [(0, 5), (0, 8), (2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (6, 9)],
  weights := [25, 25, 49, 25, 49, 25, 49, 25, 25],
  dualCuts := [(414, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0410_valid : lpqSparseCertificateCheck lpqOrder10Cert0410 = true := by
  decide +kernel

def lpqOrder10Cert0411 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1163,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (2, 8), (3, 8), (4, 8), (5, 9), (6, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 9), (2, 9), (3, 9), (4, 9), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (2 : ℚ))), (142, ((25 : ℚ) / (2 : ℚ))), (272, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0411_valid : lpqSparseCertificateCheck lpqOrder10Cert0411 = true := by
  decide +kernel

def lpqOrder10Cert0412 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1164,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (2, 8), (3, 8), (4, 8), (5, 9), (6, 9), (8, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 9), (5, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0412_valid : lpqSparseCertificateCheck lpqOrder10Cert0412 = true := by
  decide +kernel

def lpqOrder10Cert0413 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1165,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 8), (3, 8), (4, 8), (5, 9), (6, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (1, 9), (2, 9), (3, 9), (4, 9), (5, 7), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25, 49, 49, 49, 25, 49, 25],
  dualCuts := [(207, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0413_valid : lpqSparseCertificateCheck lpqOrder10Cert0413 = true := by
  decide +kernel

def lpqOrder10Cert0414 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1166,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 8), (3, 8), (4, 8), (5, 9), (6, 9), (8, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(415, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0414_valid : lpqSparseCertificateCheck lpqOrder10Cert0414 = true := by
  decide +kernel

def lpqOrder10Cert0415 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1167,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 8), (4, 8), (5, 9), (6, 9)],
  demands := [(1, 9), (2, 9), (3, 9), (4, 9), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0415_valid : lpqSparseCertificateCheck lpqOrder10Cert0415 = true := by
  decide +kernel

def lpqOrder10Cert0416 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1168,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 8), (4, 8), (5, 9), (6, 9), (8, 9)],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0416_valid : lpqSparseCertificateCheck lpqOrder10Cert0416 = true := by
  decide +kernel

def lpqOrder10Cert0417 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1185,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (2, 3), (2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0417_valid : lpqSparseCertificateCheck lpqOrder10Cert0417 = true := by
  decide +kernel

def lpqOrder10Cert0418 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1186,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0418_valid : lpqSparseCertificateCheck lpqOrder10Cert0418 = true := by
  decide +kernel

def lpqOrder10Cert0419 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1187,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0419_valid : lpqSparseCertificateCheck lpqOrder10Cert0419 = true := by
  decide +kernel

def lpqOrder10Cert0420 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1188,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25],
  dualCuts := [(286, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0420_valid : lpqSparseCertificateCheck lpqOrder10Cert0420 = true := by
  decide +kernel

def lpqOrder10Cert0421 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1189,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0421_valid : lpqSparseCertificateCheck lpqOrder10Cert0421 = true := by
  decide +kernel

def lpqOrder10Cert0422 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1190,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0422_valid : lpqSparseCertificateCheck lpqOrder10Cert0422 = true := by
  decide +kernel

def lpqOrder10Cert0423 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1213,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (3, 5), (4, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(65, ((49 : ℚ) / (2 : ℚ))), (272, ((49 : ℚ) / (2 : ℚ))), (273, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0423_valid : lpqSparseCertificateCheck lpqOrder10Cert0423 = true := by
  decide +kernel

def lpqOrder10Cert0424 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1214,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (1, 5), (3, 5), (4, 5), (6, 8), (6, 9), (7, 9)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25, 49, 25],
  dualCuts := [(272, ((49 : ℚ) / (2 : ℚ))), (399, ((1 : ℚ) / (2 : ℚ))), (415, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0424_valid : lpqSparseCertificateCheck lpqOrder10Cert0424 = true := by
  decide +kernel

def lpqOrder10Cert0425 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1215,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 5), (3, 5), (4, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0425_valid : lpqSparseCertificateCheck lpqOrder10Cert0425 = true := by
  decide +kernel

def lpqOrder10Cert0426 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1217,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0426_valid : lpqSparseCertificateCheck lpqOrder10Cert0426 = true := by
  decide +kernel

def lpqOrder10Cert0427 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1218,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (6, 8), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0427_valid : lpqSparseCertificateCheck lpqOrder10Cert0427 = true := by
  decide +kernel

def lpqOrder10Cert0428 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1219,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(6, 9), (7, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0428_valid : lpqSparseCertificateCheck lpqOrder10Cert0428 = true := by
  decide +kernel

def lpqOrder10Cert0429 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1234,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (2, 7), (3, 8), (4, 9), (5, 9), (7, 9)],
  demands := [(1, 6), (1, 8), (2, 6), (2, 8), (3, 4), (3, 5), (3, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(347, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0429_valid : lpqSparseCertificateCheck lpqOrder10Cert0429 = true := by
  decide +kernel

def lpqOrder10Cert0430 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1235,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (8, 9)],
  demands := [(0, 2), (0, 3), (0, 9), (4, 6), (4, 7), (5, 6), (5, 7), (6, 8)],
  weights := [25, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(414, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0430_valid : lpqSparseCertificateCheck lpqOrder10Cert0430 = true := by
  decide +kernel

def lpqOrder10Cert0431 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1236,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (8, 9)],
  demands := [(4, 6), (4, 7), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0431_valid : lpqSparseCertificateCheck lpqOrder10Cert0431 = true := by
  decide +kernel

end Erdos23
