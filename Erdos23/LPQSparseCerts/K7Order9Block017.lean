module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0408 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1088,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (2, 6), (3, 5), (4, 6), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 2), (0, 4), (1, 3), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0408_valid : lpqSparseCertificateCheck lpqK7Order9Cert0408 = true := by
  decide +kernel

def lpqK7Order9Cert0409 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1089,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 4), (2, 6), (3, 4), (3, 5), (6, 7), (6, 8)],
  demands := [(0, 4), (0, 5), (3, 7), (3, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(28, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0409_valid : lpqSparseCertificateCheck lpqK7Order9Cert0409 = true := by
  decide +kernel

def lpqK7Order9Cert0410 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1090,
  edges := [(0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 6), (3, 5), (4, 5), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 3), (0, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0410_valid : lpqSparseCertificateCheck lpqK7Order9Cert0410 = true := by
  decide +kernel

def lpqK7Order9Cert0411 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1092,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6)],
  demands := [(0, 1), (0, 2), (0, 4), (1, 2), (2, 3), (5, 7), (5, 8)],
  weights := [25, 49, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((1 : ℚ) / (2 : ℚ))), (26, ((49 : ℚ) / (2 : ℚ))), (59, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0411_valid : lpqSparseCertificateCheck lpqK7Order9Cert0411 = true := by
  decide +kernel

def lpqK7Order9Cert0412 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1094,
  edges := [(0, 8), (1, 7), (2, 5), (3, 7), (3, 8), (4, 5), (4, 6), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 5), (1, 5), (2, 7), (2, 8), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(18, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0412_valid : lpqSparseCertificateCheck lpqK7Order9Cert0412 = true := by
  decide +kernel

def lpqK7Order9Cert0413 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1095,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 1), (0, 2), (0, 3), (1, 2)],
  weights := [25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (22, ((25 : ℚ) / (2 : ℚ))), (55, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0413_valid : lpqSparseCertificateCheck lpqK7Order9Cert0413 = true := by
  decide +kernel

def lpqK7Order9Cert0414 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1096,
  edges := [(0, 4), (1, 6), (1, 7), (1, 8), (2, 3), (2, 6), (3, 5), (4, 5), (5, 6)],
  demands := [(0, 1), (0, 2), (3, 7), (3, 8), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(193, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0414_valid : lpqSparseCertificateCheck lpqK7Order9Cert0414 = true := by
  decide +kernel

def lpqK7Order9Cert0415 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1097,
  edges := [(0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (2, 4), (2, 6), (3, 4), (3, 5)],
  demands := [(0, 3), (4, 7), (4, 8), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(63, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0415_valid : lpqSparseCertificateCheck lpqK7Order9Cert0415 = true := by
  decide +kernel

def lpqK7Order9Cert0416 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1098,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 6), (3, 5), (4, 5), (5, 6)],
  demands := [(3, 7), (3, 8), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(63, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0416_valid : lpqSparseCertificateCheck lpqK7Order9Cert0416 = true := by
  decide +kernel

def lpqK7Order9Cert0417 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1100,
  edges := [(0, 6), (1, 5), (2, 5), (2, 6), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6)],
  demands := [(0, 1), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(196, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0417_valid : lpqSparseCertificateCheck lpqK7Order9Cert0417 = true := by
  decide +kernel

def lpqK7Order9Cert0418 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1101,
  edges := [(0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (2, 3), (2, 5), (3, 4), (4, 5), (4, 6)],
  demands := [(0, 2), (3, 7), (3, 8), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(63, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0418_valid : lpqSparseCertificateCheck lpqK7Order9Cert0418 = true := by
  decide +kernel

def lpqK7Order9Cert0419 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1102,
  edges := [(0, 8), (1, 4), (2, 6), (2, 8), (3, 5), (3, 7), (4, 7), (5, 6), (5, 8), (6, 7)],
  demands := [(0, 1), (0, 7), (1, 2), (1, 5), (4, 8)],
  weights := [49, 25, 25, 25, 25],
  dualCuts := [(9, ((24 : ℚ) / (1 : ℚ))), (73, ((1 : ℚ) / (1 : ℚ))), (255, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0419_valid : lpqSparseCertificateCheck lpqK7Order9Cert0419 = true := by
  decide +kernel

def lpqK7Order9Cert0420 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1103,
  edges := [(0, 7), (1, 7), (1, 8), (2, 5), (2, 6), (3, 4), (3, 8), (4, 6), (5, 7), (5, 8), (6, 8)],
  demands := [(0, 3), (0, 6), (4, 7)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0420_valid : lpqSparseCertificateCheck lpqK7Order9Cert0420 = true := by
  decide +kernel

def lpqK7Order9Cert0421 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1104,
  edges := [(0, 3), (1, 6), (1, 7), (1, 8), (2, 5), (2, 6), (3, 5), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 6), (0, 7), (0, 8), (1, 3)],
  weights := [25, 25, 25, 25],
  dualCuts := [(251, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0421_valid : lpqSparseCertificateCheck lpqK7Order9Cert0421 = true := by
  decide +kernel

def lpqK7Order9Cert0422 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1105,
  edges := [(0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 4), (2, 6), (3, 4), (3, 5)],
  demands := [(0, 3), (1, 2), (4, 7), (4, 8), (5, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(30, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0422_valid : lpqSparseCertificateCheck lpqK7Order9Cert0422 = true := by
  decide +kernel

def lpqK7Order9Cert0423 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1106,
  edges := [(0, 4), (0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 6), (3, 5), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 2), (3, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0423_valid : lpqSparseCertificateCheck lpqK7Order9Cert0423 = true := by
  decide +kernel

def lpqK7Order9Cert0424 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1107,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 5), (3, 4), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 3), (4, 7), (4, 8)],
  weights := [25, 25, 25],
  dualCuts := [(15, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0424_valid : lpqSparseCertificateCheck lpqK7Order9Cert0424 = true := by
  decide +kernel

def lpqK7Order9Cert0425 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1108,
  edges := [(0, 5), (0, 7), (0, 8), (1, 4), (1, 5), (2, 3), (2, 6), (3, 4), (4, 6), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0425_valid : lpqSparseCertificateCheck lpqK7Order9Cert0425 = true := by
  decide +kernel

def lpqK7Order9Cert0426 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1114,
  edges := [(0, 5), (0, 6), (1, 2), (1, 6), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 7), (4, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0426_valid : lpqSparseCertificateCheck lpqK7Order9Cert0426 = true := by
  decide +kernel

def lpqK7Order9Cert0427 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1115,
  edges := [(0, 4), (0, 6), (1, 2), (1, 6), (2, 5), (3, 4), (3, 6), (3, 7), (3, 8), (4, 5), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0427_valid : lpqSparseCertificateCheck lpqK7Order9Cert0427 = true := by
  decide +kernel

def lpqK7Order9Cert0428 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1118,
  edges := [(0, 4), (0, 7), (0, 8), (1, 3), (1, 7), (1, 8), (2, 3), (2, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(2, 5), (2, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0428_valid : lpqSparseCertificateCheck lpqK7Order9Cert0428 = true := by
  decide +kernel

def lpqK7Order9Cert0429 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1119,
  edges := [(0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4), (2, 7), (2, 8), (3, 6), (4, 6), (5, 6), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0429_valid : lpqSparseCertificateCheck lpqK7Order9Cert0429 = true := by
  decide +kernel

def lpqK7Order9Cert0430 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1120,
  edges := [(0, 3), (0, 7), (0, 8), (1, 2), (1, 7), (1, 8), (2, 4), (3, 4), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0430_valid : lpqSparseCertificateCheck lpqK7Order9Cert0430 = true := by
  decide +kernel

def lpqK7Order9Cert0431 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1137,
  edges := [(0, 4), (1, 3), (2, 3), (2, 4), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0431_valid : lpqSparseCertificateCheck lpqK7Order9Cert0431 = true := by
  decide +kernel

end Erdos23
