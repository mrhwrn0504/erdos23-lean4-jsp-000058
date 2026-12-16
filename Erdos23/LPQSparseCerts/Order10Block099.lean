module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2376 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5954,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2376_valid : lpqSparseCertificateCheck lpqOrder10Cert2376 = true := by
  decide +kernel

def lpqOrder10Cert2377 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5960,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 1), (2, 9), (3, 9), (4, 7), (4, 8), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2377_valid : lpqSparseCertificateCheck lpqOrder10Cert2377 = true := by
  decide +kernel

def lpqOrder10Cert2378 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5963,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 2), (5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2378_valid : lpqSparseCertificateCheck lpqOrder10Cert2378 = true := by
  decide +kernel

def lpqOrder10Cert2379 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5965,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2379_valid : lpqSparseCertificateCheck lpqOrder10Cert2379 = true := by
  decide +kernel

def lpqOrder10Cert2380 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5966,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2380_valid : lpqSparseCertificateCheck lpqOrder10Cert2380 = true := by
  decide +kernel

def lpqOrder10Cert2381 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5967,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2381_valid : lpqSparseCertificateCheck lpqOrder10Cert2381 = true := by
  decide +kernel

def lpqOrder10Cert2382 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5977,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 9)],
  demands := [(2, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2382_valid : lpqSparseCertificateCheck lpqOrder10Cert2382 = true := by
  decide +kernel

def lpqOrder10Cert2383 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5978,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(2, 3), (2, 4), (5, 6), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2383_valid : lpqSparseCertificateCheck lpqOrder10Cert2383 = true := by
  decide +kernel

def lpqOrder10Cert2384 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5979,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 4), (2, 4), (5, 6), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(40, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2384_valid : lpqSparseCertificateCheck lpqOrder10Cert2384 = true := by
  decide +kernel

def lpqOrder10Cert2385 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5980,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 3), (1, 4), (5, 6), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2385_valid : lpqSparseCertificateCheck lpqOrder10Cert2385 = true := by
  decide +kernel

def lpqOrder10Cert2386 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5981,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2386_valid : lpqSparseCertificateCheck lpqOrder10Cert2386 = true := by
  decide +kernel

def lpqOrder10Cert2387 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5982,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (6, 9)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2387_valid : lpqSparseCertificateCheck lpqOrder10Cert2387 = true := by
  decide +kernel

def lpqOrder10Cert2388 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6000,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2388_valid : lpqSparseCertificateCheck lpqOrder10Cert2388 = true := by
  decide +kernel

def lpqOrder10Cert2389 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6001,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(1, 4), (3, 4), (5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2389_valid : lpqSparseCertificateCheck lpqOrder10Cert2389 = true := by
  decide +kernel

def lpqOrder10Cert2390 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6002,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 3), (5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2390_valid : lpqSparseCertificateCheck lpqOrder10Cert2390 = true := by
  decide +kernel

def lpqOrder10Cert2391 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6004,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(0, 1), (5, 6), (5, 8), (6, 7), (6, 9)],
  weights := [25, 49, 25, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2391_valid : lpqSparseCertificateCheck lpqOrder10Cert2391 = true := by
  decide +kernel

def lpqOrder10Cert2392 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6005,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2392_valid : lpqSparseCertificateCheck lpqOrder10Cert2392 = true := by
  decide +kernel

def lpqOrder10Cert2393 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6011,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 2), (2, 3), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2393_valid : lpqSparseCertificateCheck lpqOrder10Cert2393 = true := by
  decide +kernel

def lpqOrder10Cert2394 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6012,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8)],
  demands := [(0, 4), (1, 3), (3, 4), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(169, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2394_valid : lpqSparseCertificateCheck lpqOrder10Cert2394 = true := by
  decide +kernel

def lpqOrder10Cert2395 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6013,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 4), (3, 4), (5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(297, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2395_valid : lpqSparseCertificateCheck lpqOrder10Cert2395 = true := by
  decide +kernel

def lpqOrder10Cert2396 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6014,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2396_valid : lpqSparseCertificateCheck lpqOrder10Cert2396 = true := by
  decide +kernel

def lpqOrder10Cert2397 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6015,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (1, 3), (5, 6), (5, 8), (6, 7), (6, 9)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2397_valid : lpqSparseCertificateCheck lpqOrder10Cert2397 = true := by
  decide +kernel

def lpqOrder10Cert2398 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6016,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2398_valid : lpqSparseCertificateCheck lpqOrder10Cert2398 = true := by
  decide +kernel

def lpqOrder10Cert2399 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6028,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 2), (1, 5), (2, 4), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2399_valid : lpqSparseCertificateCheck lpqOrder10Cert2399 = true := by
  decide +kernel

end Erdos23
