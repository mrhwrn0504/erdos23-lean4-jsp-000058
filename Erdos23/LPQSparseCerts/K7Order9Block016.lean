module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0384 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1033,
  edges := [(0, 3), (0, 6), (0, 7), (0, 8), (1, 2), (1, 4), (1, 5), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0384_valid : lpqSparseCertificateCheck lpqK7Order9Cert0384 = true := by
  decide +kernel

def lpqK7Order9Cert0385 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1037,
  edges := [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0385_valid : lpqSparseCertificateCheck lpqK7Order9Cert0385 = true := by
  decide +kernel

def lpqK7Order9Cert0386 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1042,
  edges := [(0, 5), (0, 6), (1, 3), (1, 6), (2, 3), (2, 5), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(3, 7), (3, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0386_valid : lpqSparseCertificateCheck lpqK7Order9Cert0386 = true := by
  decide +kernel

def lpqK7Order9Cert0387 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1043,
  edges := [(0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4), (3, 6), (4, 6), (5, 6), (6, 7), (6, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0387_valid : lpqSparseCertificateCheck lpqK7Order9Cert0387 = true := by
  decide +kernel

def lpqK7Order9Cert0388 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1046,
  edges := [(0, 5), (0, 6), (1, 4), (1, 6), (2, 4), (2, 5), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6)],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0388_valid : lpqSparseCertificateCheck lpqK7Order9Cert0388 = true := by
  decide +kernel

def lpqK7Order9Cert0389 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1047,
  edges := [(0, 4), (0, 6), (1, 3), (1, 6), (2, 3), (2, 4), (2, 6), (3, 5), (4, 5), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0389_valid : lpqSparseCertificateCheck lpqK7Order9Cert0389 = true := by
  decide +kernel

def lpqK7Order9Cert0390 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1053,
  edges := [(0, 8), (1, 5), (2, 4), (3, 6), (3, 7), (4, 7), (5, 6), (6, 8), (7, 8)],
  demands := [(0, 1), (0, 2), (1, 2), (1, 7), (2, 6), (4, 5)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (17, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0390_valid : lpqSparseCertificateCheck lpqK7Order9Cert0390 = true := by
  decide +kernel

def lpqK7Order9Cert0391 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1054,
  edges := [(0, 8), (1, 5), (2, 6), (2, 7), (3, 4), (3, 8), (4, 7), (5, 6), (6, 8), (7, 8)],
  demands := [(0, 1), (1, 3), (1, 7), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(17, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0391_valid : lpqSparseCertificateCheck lpqK7Order9Cert0391 = true := by
  decide +kernel

def lpqK7Order9Cert0392 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1055,
  edges := [(0, 8), (1, 7), (1, 8), (2, 6), (2, 8), (3, 5), (3, 7), (4, 5), (4, 6)],
  demands := [(0, 3), (0, 4), (1, 4), (2, 3), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(60, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0392_valid : lpqSparseCertificateCheck lpqK7Order9Cert0392 = true := by
  decide +kernel

def lpqK7Order9Cert0393 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1056,
  edges := [(0, 8), (1, 6), (1, 8), (2, 5), (2, 7), (3, 4), (3, 8), (4, 7), (5, 6), (7, 8)],
  demands := [(0, 5), (3, 5), (4, 6)],
  weights := [25, 25, 25],
  dualCuts := [(51, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0393_valid : lpqSparseCertificateCheck lpqK7Order9Cert0393 = true := by
  decide +kernel

def lpqK7Order9Cert0394 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1057,
  edges := [(0, 8), (1, 6), (1, 7), (2, 5), (2, 8), (3, 4), (3, 8), (4, 7), (5, 6), (6, 8), (7, 8)],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0394_valid : lpqSparseCertificateCheck lpqK7Order9Cert0394 = true := by
  decide +kernel

def lpqK7Order9Cert0395 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1065,
  edges := [(0, 8), (1, 7), (2, 5), (3, 6), (3, 8), (4, 5), (4, 6), (6, 7), (7, 8)],
  demands := [(0, 2), (0, 4), (1, 5), (2, 3), (2, 7), (5, 8)],
  weights := [49, 25, 25, 25, 25, 25],
  dualCuts := [(26, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0395_valid : lpqSparseCertificateCheck lpqK7Order9Cert0395 = true := by
  decide +kernel

def lpqK7Order9Cert0396 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1067,
  edges := [(0, 8), (1, 7), (2, 6), (3, 5), (3, 8), (4, 5), (4, 7), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 4), (1, 3), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(89, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0396_valid : lpqSparseCertificateCheck lpqK7Order9Cert0396 = true := by
  decide +kernel

def lpqK7Order9Cert0397 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1069,
  edges := [(0, 8), (1, 7), (2, 6), (3, 5), (3, 7), (4, 5), (4, 6), (5, 8), (6, 8), (7, 8)],
  demands := [(1, 2), (1, 4), (2, 3)],
  weights := [25, 25, 25],
  dualCuts := [(42, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0397_valid : lpqSparseCertificateCheck lpqK7Order9Cert0397 = true := by
  decide +kernel

def lpqK7Order9Cert0398 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1073,
  edges := [(0, 8), (1, 7), (2, 5), (2, 6), (3, 4), (3, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8)],
  demands := [(0, 1), (1, 6)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0398_valid : lpqSparseCertificateCheck lpqK7Order9Cert0398 = true := by
  decide +kernel

def lpqK7Order9Cert0399 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1074,
  edges := [(0, 8), (1, 7), (1, 8), (2, 5), (2, 6), (3, 4), (3, 7), (4, 6), (5, 7), (5, 8), (6, 8)],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0399_valid : lpqSparseCertificateCheck lpqK7Order9Cert0399 = true := by
  decide +kernel

def lpqK7Order9Cert0400 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1075,
  edges := [(0, 8), (1, 7), (1, 8), (2, 4), (2, 6), (3, 4), (3, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  demands := [(0, 4), (1, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0400_valid : lpqSparseCertificateCheck lpqK7Order9Cert0400 = true := by
  decide +kernel

def lpqK7Order9Cert0401 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1076,
  edges := [(0, 8), (1, 6), (1, 8), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (4, 8), (5, 6), (5, 8), (7, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0401_valid : lpqSparseCertificateCheck lpqK7Order9Cert0401 = true := by
  decide +kernel

def lpqK7Order9Cert0402 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1079,
  edges := [(0, 8), (1, 7), (2, 6), (2, 8), (3, 5), (3, 8), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 4), (0, 7), (1, 8)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0402_valid : lpqSparseCertificateCheck lpqK7Order9Cert0402 = true := by
  decide +kernel

def lpqK7Order9Cert0403 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1081,
  edges := [(0, 8), (1, 7), (1, 8), (2, 5), (2, 6), (3, 4), (3, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7)],
  demands := [(0, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0403_valid : lpqSparseCertificateCheck lpqK7Order9Cert0403 = true := by
  decide +kernel

def lpqK7Order9Cert0404 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1082,
  edges := [(0, 8), (1, 6), (1, 8), (2, 5), (2, 7), (3, 4), (3, 7), (4, 6), (4, 8), (5, 6), (5, 8), (6, 7), (7, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0404_valid : lpqSparseCertificateCheck lpqK7Order9Cert0404 = true := by
  decide +kernel

def lpqK7Order9Cert0405 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1085,
  edges := [(0, 7), (1, 7), (1, 8), (2, 6), (2, 8), (3, 5), (3, 8), (4, 5), (4, 6)],
  demands := [(0, 2), (0, 3), (0, 4), (1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(190, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0405_valid : lpqSparseCertificateCheck lpqK7Order9Cert0405 = true := by
  decide +kernel

def lpqK7Order9Cert0406 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1086,
  edges := [(0, 6), (1, 6), (1, 8), (2, 5), (2, 8), (3, 4), (3, 8), (4, 7), (5, 7), (7, 8)],
  demands := [(0, 2), (0, 3), (0, 7), (4, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(222, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0406_valid : lpqSparseCertificateCheck lpqK7Order9Cert0406 = true := by
  decide +kernel

def lpqK7Order9Cert0407 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1087,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (2, 7), (2, 8), (3, 4), (3, 6), (4, 5)],
  demands := [(0, 4), (0, 6), (1, 5), (1, 7), (1, 8), (2, 6), (3, 7), (3, 8)],
  weights := [25, 49, 25, 49, 49, 25, 25, 25],
  dualCuts := [(45, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0407_valid : lpqSparseCertificateCheck lpqK7Order9Cert0407 = true := by
  decide +kernel

end Erdos23
