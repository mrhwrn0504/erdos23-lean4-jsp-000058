module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1392 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3755,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1392_valid : lpqSparseCertificateCheck lpqOrder10Cert1392 = true := by
  decide +kernel

def lpqOrder10Cert1393 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3756,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1393_valid : lpqSparseCertificateCheck lpqOrder10Cert1393 = true := by
  decide +kernel

def lpqOrder10Cert1394 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3758,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1394_valid : lpqSparseCertificateCheck lpqOrder10Cert1394 = true := by
  decide +kernel

def lpqOrder10Cert1395 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3759,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1395_valid : lpqSparseCertificateCheck lpqOrder10Cert1395 = true := by
  decide +kernel

def lpqOrder10Cert1396 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3760,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1396_valid : lpqSparseCertificateCheck lpqOrder10Cert1396 = true := by
  decide +kernel

def lpqOrder10Cert1397 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3761,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 3), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1397_valid : lpqSparseCertificateCheck lpqOrder10Cert1397 = true := by
  decide +kernel

def lpqOrder10Cert1398 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3762,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(478, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1398_valid : lpqSparseCertificateCheck lpqOrder10Cert1398 = true := by
  decide +kernel

def lpqOrder10Cert1399 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3763,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1399_valid : lpqSparseCertificateCheck lpqOrder10Cert1399 = true := by
  decide +kernel

def lpqOrder10Cert1400 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3764,
  edges := [(0, 6), (0, 7), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 4), (0, 5), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1400_valid : lpqSparseCertificateCheck lpqOrder10Cert1400 = true := by
  decide +kernel

def lpqOrder10Cert1401 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3765,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1401_valid : lpqSparseCertificateCheck lpqOrder10Cert1401 = true := by
  decide +kernel

def lpqOrder10Cert1402 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3768,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1402_valid : lpqSparseCertificateCheck lpqOrder10Cert1402 = true := by
  decide +kernel

def lpqOrder10Cert1403 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3769,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1403_valid : lpqSparseCertificateCheck lpqOrder10Cert1403 = true := by
  decide +kernel

def lpqOrder10Cert1404 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3770,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1404_valid : lpqSparseCertificateCheck lpqOrder10Cert1404 = true := by
  decide +kernel

def lpqOrder10Cert1405 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3771,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1405_valid : lpqSparseCertificateCheck lpqOrder10Cert1405 = true := by
  decide +kernel

def lpqOrder10Cert1406 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3773,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 4), (0, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1406_valid : lpqSparseCertificateCheck lpqOrder10Cert1406 = true := by
  decide +kernel

def lpqOrder10Cert1407 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3774,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1407_valid : lpqSparseCertificateCheck lpqOrder10Cert1407 = true := by
  decide +kernel

def lpqOrder10Cert1408 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3775,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1408_valid : lpqSparseCertificateCheck lpqOrder10Cert1408 = true := by
  decide +kernel

def lpqOrder10Cert1409 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3815,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1409_valid : lpqSparseCertificateCheck lpqOrder10Cert1409 = true := by
  decide +kernel

def lpqOrder10Cert1410 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3816,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1410_valid : lpqSparseCertificateCheck lpqOrder10Cert1410 = true := by
  decide +kernel

def lpqOrder10Cert1411 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3817,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1411_valid : lpqSparseCertificateCheck lpqOrder10Cert1411 = true := by
  decide +kernel

def lpqOrder10Cert1412 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3819,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1412_valid : lpqSparseCertificateCheck lpqOrder10Cert1412 = true := by
  decide +kernel

def lpqOrder10Cert1413 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3821,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(3, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1413_valid : lpqSparseCertificateCheck lpqOrder10Cert1413 = true := by
  decide +kernel

def lpqOrder10Cert1414 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3822,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1414_valid : lpqSparseCertificateCheck lpqOrder10Cert1414 = true := by
  decide +kernel

def lpqOrder10Cert1415 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3823,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1415_valid : lpqSparseCertificateCheck lpqOrder10Cert1415 = true := by
  decide +kernel

end Erdos23
