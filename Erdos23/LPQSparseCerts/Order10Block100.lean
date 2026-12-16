module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2400 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6029,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2400_valid : lpqSparseCertificateCheck lpqOrder10Cert2400 = true := by
  decide +kernel

def lpqOrder10Cert2401 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6030,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2401_valid : lpqSparseCertificateCheck lpqOrder10Cert2401 = true := by
  decide +kernel

def lpqOrder10Cert2402 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6044,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (5, 6), (5, 9), (6, 7), (6, 8)],
  weights := [25, 49, 25, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2402_valid : lpqSparseCertificateCheck lpqOrder10Cert2402 = true := by
  decide +kernel

def lpqOrder10Cert2403 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6045,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (6, 7), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2403_valid : lpqSparseCertificateCheck lpqOrder10Cert2403 = true := by
  decide +kernel

def lpqOrder10Cert2404 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6051,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 4), (5, 6), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(32, ((24 : ℚ) / (1 : ℚ))), (495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2404_valid : lpqSparseCertificateCheck lpqOrder10Cert2404 = true := by
  decide +kernel

def lpqOrder10Cert2405 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6052,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2405_valid : lpqSparseCertificateCheck lpqOrder10Cert2405 = true := by
  decide +kernel

def lpqOrder10Cert2406 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6061,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2406_valid : lpqSparseCertificateCheck lpqOrder10Cert2406 = true := by
  decide +kernel

def lpqOrder10Cert2407 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6114,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8)],
  demands := [(1, 9), (2, 8), (2, 9), (3, 7), (4, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2407_valid : lpqSparseCertificateCheck lpqOrder10Cert2407 = true := by
  decide +kernel

def lpqOrder10Cert2408 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6121,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(282, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2408_valid : lpqSparseCertificateCheck lpqOrder10Cert2408 = true := by
  decide +kernel

def lpqOrder10Cert2409 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6123,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(0, 1), (4, 8), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2409_valid : lpqSparseCertificateCheck lpqOrder10Cert2409 = true := by
  decide +kernel

def lpqOrder10Cert2410 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6124,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 8)],
  demands := [(1, 9), (2, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2410_valid : lpqSparseCertificateCheck lpqOrder10Cert2410 = true := by
  decide +kernel

def lpqOrder10Cert2411 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6160,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 8), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2411_valid : lpqSparseCertificateCheck lpqOrder10Cert2411 = true := by
  decide +kernel

def lpqOrder10Cert2412 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6161,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2412_valid : lpqSparseCertificateCheck lpqOrder10Cert2412 = true := by
  decide +kernel

def lpqOrder10Cert2413 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6165,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2413_valid : lpqSparseCertificateCheck lpqOrder10Cert2413 = true := by
  decide +kernel

def lpqOrder10Cert2414 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6166,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2414_valid : lpqSparseCertificateCheck lpqOrder10Cert2414 = true := by
  decide +kernel

def lpqOrder10Cert2415 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6169,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2415_valid : lpqSparseCertificateCheck lpqOrder10Cert2415 = true := by
  decide +kernel

def lpqOrder10Cert2416 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6191,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(2, 3), (2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2416_valid : lpqSparseCertificateCheck lpqOrder10Cert2416 = true := by
  decide +kernel

def lpqOrder10Cert2417 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6192,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 4), (5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (264, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2417_valid : lpqSparseCertificateCheck lpqOrder10Cert2417 = true := by
  decide +kernel

def lpqOrder10Cert2418 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6193,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2418_valid : lpqSparseCertificateCheck lpqOrder10Cert2418 = true := by
  decide +kernel

def lpqOrder10Cert2419 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6194,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 3), (1, 4), (5, 6), (5, 9), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2419_valid : lpqSparseCertificateCheck lpqOrder10Cert2419 = true := by
  decide +kernel

def lpqOrder10Cert2420 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6195,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2420_valid : lpqSparseCertificateCheck lpqOrder10Cert2420 = true := by
  decide +kernel

def lpqOrder10Cert2421 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6206,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2421_valid : lpqSparseCertificateCheck lpqOrder10Cert2421 = true := by
  decide +kernel

def lpqOrder10Cert2422 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6208,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 4), (5, 6), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2422_valid : lpqSparseCertificateCheck lpqOrder10Cert2422 = true := by
  decide +kernel

def lpqOrder10Cert2423 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6209,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 3), (5, 6), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2423_valid : lpqSparseCertificateCheck lpqOrder10Cert2423 = true := by
  decide +kernel

end Erdos23
