module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2352 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5888,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9)],
  demands := [(1, 2), (2, 3), (2, 4), (2, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (18, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2352_valid : lpqSparseCertificateCheck lpqOrder10Cert2352 = true := by
  decide +kernel

def lpqOrder10Cert2353 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5890,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 2), (2, 3), (2, 4), (5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2353_valid : lpqSparseCertificateCheck lpqOrder10Cert2353 = true := by
  decide +kernel

def lpqOrder10Cert2354 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5891,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 4), (2, 4), (5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2354_valid : lpqSparseCertificateCheck lpqOrder10Cert2354 = true := by
  decide +kernel

def lpqOrder10Cert2355 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5893,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2355_valid : lpqSparseCertificateCheck lpqOrder10Cert2355 = true := by
  decide +kernel

def lpqOrder10Cert2356 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5902,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 9)],
  demands := [(2, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2356_valid : lpqSparseCertificateCheck lpqOrder10Cert2356 = true := by
  decide +kernel

def lpqOrder10Cert2357 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5905,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 8), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2357_valid : lpqSparseCertificateCheck lpqOrder10Cert2357 = true := by
  decide +kernel

def lpqOrder10Cert2358 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5907,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9)],
  demands := [(1, 4), (3, 4), (5, 6), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(40, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2358_valid : lpqSparseCertificateCheck lpqOrder10Cert2358 = true := by
  decide +kernel

def lpqOrder10Cert2359 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5908,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8)],
  demands := [(2, 4), (5, 6), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2359_valid : lpqSparseCertificateCheck lpqOrder10Cert2359 = true := by
  decide +kernel

def lpqOrder10Cert2360 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5909,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8)],
  demands := [(1, 3), (1, 4), (5, 6), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2360_valid : lpqSparseCertificateCheck lpqOrder10Cert2360 = true := by
  decide +kernel

def lpqOrder10Cert2361 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5910,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8)],
  demands := [(1, 4), (5, 6), (5, 9), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2361_valid : lpqSparseCertificateCheck lpqOrder10Cert2361 = true := by
  decide +kernel

def lpqOrder10Cert2362 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5911,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8)],
  demands := [(5, 6), (6, 9)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2362_valid : lpqSparseCertificateCheck lpqOrder10Cert2362 = true := by
  decide +kernel

def lpqOrder10Cert2363 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5927,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 9), (5, 8), (5, 9), (6, 8), (7, 9)],
  demands := [(2, 8), (4, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2363_valid : lpqSparseCertificateCheck lpqOrder10Cert2363 = true := by
  decide +kernel

def lpqOrder10Cert2364 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5930,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 7), (2, 7), (2, 9), (3, 8), (4, 9), (5, 8), (6, 8), (7, 8)],
  demands := [(1, 4), (3, 9), (4, 8), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2364_valid : lpqSparseCertificateCheck lpqOrder10Cert2364 = true := by
  decide +kernel

def lpqOrder10Cert2365 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5932,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 4), (5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2365_valid : lpqSparseCertificateCheck lpqOrder10Cert2365 = true := by
  decide +kernel

def lpqOrder10Cert2366 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5933,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(2, 4), (5, 6), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2366_valid : lpqSparseCertificateCheck lpqOrder10Cert2366 = true := by
  decide +kernel

def lpqOrder10Cert2367 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5935,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 9), (5, 8), (5, 9), (6, 8), (7, 8), (7, 9)],
  demands := [(4, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2367_valid : lpqSparseCertificateCheck lpqOrder10Cert2367 = true := by
  decide +kernel

def lpqOrder10Cert2368 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5937,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8)],
  demands := [(1, 3), (3, 4), (5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2368_valid : lpqSparseCertificateCheck lpqOrder10Cert2368 = true := by
  decide +kernel

def lpqOrder10Cert2369 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5939,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  demands := [(0, 1), (0, 4), (5, 6), (5, 8), (6, 7), (6, 9)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(169, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2369_valid : lpqSparseCertificateCheck lpqOrder10Cert2369 = true := by
  decide +kernel

def lpqOrder10Cert2370 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5940,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  demands := [(5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2370_valid : lpqSparseCertificateCheck lpqOrder10Cert2370 = true := by
  decide +kernel

def lpqOrder10Cert2371 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5945,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (8, 9)],
  demands := [(0, 6), (1, 7), (2, 6), (3, 6), (4, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(41, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2371_valid : lpqSparseCertificateCheck lpqOrder10Cert2371 = true := by
  decide +kernel

def lpqOrder10Cert2372 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5946,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 2), (2, 3), (2, 4), (5, 6), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2372_valid : lpqSparseCertificateCheck lpqOrder10Cert2372 = true := by
  decide +kernel

def lpqOrder10Cert2373 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5949,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (7, 8), (8, 9)],
  demands := [(0, 6), (2, 6), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2373_valid : lpqSparseCertificateCheck lpqOrder10Cert2373 = true := by
  decide +kernel

def lpqOrder10Cert2374 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5952,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(3, 4), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2374_valid : lpqSparseCertificateCheck lpqOrder10Cert2374 = true := by
  decide +kernel

def lpqOrder10Cert2375 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5953,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 1), (1, 4), (5, 6), (5, 8), (6, 7), (6, 9)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((24 : ℚ) / (1 : ℚ))), (161, ((1 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2375_valid : lpqSparseCertificateCheck lpqOrder10Cert2375 = true := by
  decide +kernel

end Erdos23
