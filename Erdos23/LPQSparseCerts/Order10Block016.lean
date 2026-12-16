module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0384 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1067,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9), (8, 9)],
  demands := [(0, 7), (1, 6), (2, 7), (3, 7), (4, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(345, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0384_valid : lpqSparseCertificateCheck lpqOrder10Cert0384 = true := by
  decide +kernel

def lpqOrder10Cert0385 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1070,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(0, 7), (2, 7), (3, 7)],
  weights := [25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0385_valid : lpqSparseCertificateCheck lpqOrder10Cert0385 = true := by
  decide +kernel

def lpqOrder10Cert0386 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1074,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0386_valid : lpqSparseCertificateCheck lpqOrder10Cert0386 = true := by
  decide +kernel

def lpqOrder10Cert0387 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1075,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0387_valid : lpqSparseCertificateCheck lpqOrder10Cert0387 = true := by
  decide +kernel

def lpqOrder10Cert0388 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1076,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0388_valid : lpqSparseCertificateCheck lpqOrder10Cert0388 = true := by
  decide +kernel

def lpqOrder10Cert0389 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1077,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0389_valid : lpqSparseCertificateCheck lpqOrder10Cert0389 = true := by
  decide +kernel

def lpqOrder10Cert0390 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1088,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(2, 9), (3, 9), (4, 8), (5, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(377, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0390_valid : lpqSparseCertificateCheck lpqOrder10Cert0390 = true := by
  decide +kernel

def lpqOrder10Cert0391 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1091,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0391_valid : lpqSparseCertificateCheck lpqOrder10Cert0391 = true := by
  decide +kernel

def lpqOrder10Cert0392 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1100,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (3, 4), (3, 5), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0392_valid : lpqSparseCertificateCheck lpqOrder10Cert0392 = true := by
  decide +kernel

def lpqOrder10Cert0393 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1103,
  edges := [(0, 6), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (1, 4), (4, 5), (6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(40, ((25 : ℚ) / (2 : ℚ))), (64, ((25 : ℚ) / (2 : ℚ))), (136, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0393_valid : lpqSparseCertificateCheck lpqOrder10Cert0393 = true := by
  decide +kernel

def lpqOrder10Cert0394 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1106,
  edges := [(0, 6), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0394_valid : lpqSparseCertificateCheck lpqOrder10Cert0394 = true := by
  decide +kernel

def lpqOrder10Cert0395 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1107,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (8, 9)],
  demands := [(3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (2 : ℚ))), (64, ((25 : ℚ) / (2 : ℚ))), (284, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0395_valid : lpqSparseCertificateCheck lpqOrder10Cert0395 = true := by
  decide +kernel

def lpqOrder10Cert0396 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1112,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (3, 4), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(69, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0396_valid : lpqSparseCertificateCheck lpqOrder10Cert0396 = true := by
  decide +kernel

def lpqOrder10Cert0397 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1114,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 1), (0, 5), (1, 4), (4, 5), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(337, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0397_valid : lpqSparseCertificateCheck lpqOrder10Cert0397 = true := by
  decide +kernel

def lpqOrder10Cert0398 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1115,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 4), (4, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0398_valid : lpqSparseCertificateCheck lpqOrder10Cert0398 = true := by
  decide +kernel

def lpqOrder10Cert0399 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1117,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 1), (0, 5), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 49, 25, 25],
  dualCuts := [(64, ((24 : ℚ) / (1 : ℚ))), (479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0399_valid : lpqSparseCertificateCheck lpqOrder10Cert0399 = true := by
  decide +kernel

def lpqOrder10Cert0400 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1118,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(6, 7), (7, 8)],
  weights := [25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0400_valid : lpqSparseCertificateCheck lpqOrder10Cert0400 = true := by
  decide +kernel

def lpqOrder10Cert0401 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1128,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(4, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0401_valid : lpqSparseCertificateCheck lpqOrder10Cert0401 = true := by
  decide +kernel

def lpqOrder10Cert0402 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1129,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0402_valid : lpqSparseCertificateCheck lpqOrder10Cert0402 = true := by
  decide +kernel

def lpqOrder10Cert0403 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1136,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (2 : ℚ))), (280, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0403_valid : lpqSparseCertificateCheck lpqOrder10Cert0403 = true := by
  decide +kernel

def lpqOrder10Cert0404 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1138,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (2 : ℚ))), (414, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0404_valid : lpqSparseCertificateCheck lpqOrder10Cert0404 = true := by
  decide +kernel

def lpqOrder10Cert0405 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1141,
  edges := [(0, 6), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0405_valid : lpqSparseCertificateCheck lpqOrder10Cert0405 = true := by
  decide +kernel

def lpqOrder10Cert0406 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1142,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0406_valid : lpqSparseCertificateCheck lpqOrder10Cert0406 = true := by
  decide +kernel

def lpqOrder10Cert0407 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1144,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 1), (6, 7), (6, 9), (7, 8)],
  weights := [25, 49, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ))), (479, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0407_valid : lpqSparseCertificateCheck lpqOrder10Cert0407 = true := by
  decide +kernel

end Erdos23
