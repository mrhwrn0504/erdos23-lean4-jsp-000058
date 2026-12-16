module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2424 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6211,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 4), (5, 6), (5, 8), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(32, ((49 : ℚ) / (2 : ℚ))), (463, ((1 : ℚ) / (2 : ℚ))), (495, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2424_valid : lpqSparseCertificateCheck lpqOrder10Cert2424 = true := by
  decide +kernel

def lpqOrder10Cert2425 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6212,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2425_valid : lpqSparseCertificateCheck lpqOrder10Cert2425 = true := by
  decide +kernel

def lpqOrder10Cert2426 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6219,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 2), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2426_valid : lpqSparseCertificateCheck lpqOrder10Cert2426 = true := by
  decide +kernel

def lpqOrder10Cert2427 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6220,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 4), (5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (264, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2427_valid : lpqSparseCertificateCheck lpqOrder10Cert2427 = true := by
  decide +kernel

def lpqOrder10Cert2428 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6221,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2428_valid : lpqSparseCertificateCheck lpqOrder10Cert2428 = true := by
  decide +kernel

def lpqOrder10Cert2429 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6222,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2429_valid : lpqSparseCertificateCheck lpqOrder10Cert2429 = true := by
  decide +kernel

def lpqOrder10Cert2430 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6229,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 4), (1, 4), (5, 6), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (334, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2430_valid : lpqSparseCertificateCheck lpqOrder10Cert2430 = true := by
  decide +kernel

def lpqOrder10Cert2431 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6232,
  edges := [(0, 5), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2431_valid : lpqSparseCertificateCheck lpqOrder10Cert2431 = true := by
  decide +kernel

def lpqOrder10Cert2432 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6233,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (3, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2432_valid : lpqSparseCertificateCheck lpqOrder10Cert2432 = true := by
  decide +kernel

def lpqOrder10Cert2433 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6234,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(1, 4), (5, 6), (5, 7), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2433_valid : lpqSparseCertificateCheck lpqOrder10Cert2433 = true := by
  decide +kernel

def lpqOrder10Cert2434 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6236,
  edges := [(0, 5), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 1), (5, 6), (5, 7), (5, 9), (6, 7), (6, 8)],
  weights := [25, 49, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ))), (495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2434_valid : lpqSparseCertificateCheck lpqOrder10Cert2434 = true := by
  decide +kernel

def lpqOrder10Cert2435 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6237,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2435_valid : lpqSparseCertificateCheck lpqOrder10Cert2435 = true := by
  decide +kernel

def lpqOrder10Cert2436 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6241,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2436_valid : lpqSparseCertificateCheck lpqOrder10Cert2436 = true := by
  decide +kernel

def lpqOrder10Cert2437 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6244,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (6, 9)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2437_valid : lpqSparseCertificateCheck lpqOrder10Cert2437 = true := by
  decide +kernel

def lpqOrder10Cert2438 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6252,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (6, 7), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2438_valid : lpqSparseCertificateCheck lpqOrder10Cert2438 = true := by
  decide +kernel

def lpqOrder10Cert2439 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6255,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2439_valid : lpqSparseCertificateCheck lpqOrder10Cert2439 = true := by
  decide +kernel

def lpqOrder10Cert2440 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6256,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 1), (5, 6), (5, 9), (6, 7), (6, 8)],
  weights := [25, 49, 25, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2440_valid : lpqSparseCertificateCheck lpqOrder10Cert2440 = true := by
  decide +kernel

def lpqOrder10Cert2441 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6257,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2441_valid : lpqSparseCertificateCheck lpqOrder10Cert2441 = true := by
  decide +kernel

def lpqOrder10Cert2442 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6263,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2442_valid : lpqSparseCertificateCheck lpqOrder10Cert2442 = true := by
  decide +kernel

def lpqOrder10Cert2443 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6280,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2443_valid : lpqSparseCertificateCheck lpqOrder10Cert2443 = true := by
  decide +kernel

def lpqOrder10Cert2444 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6289,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 1), (0, 3), (0, 4), (2, 4), (5, 6), (5, 8), (5, 9), (6, 7), (7, 9)],
  weights := [25, 25, 49, 25, 49, 25, 49, 25, 25],
  dualCuts := [(429, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2444_valid : lpqSparseCertificateCheck lpqOrder10Cert2444 = true := by
  decide +kernel

def lpqOrder10Cert2445 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6290,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 9)],
  demands := [(1, 3), (1, 4), (2, 4), (5, 6), (5, 7), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (227, ((25 : ℚ) / (2 : ℚ))), (332, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2445_valid : lpqSparseCertificateCheck lpqOrder10Cert2445 = true := by
  decide +kernel

def lpqOrder10Cert2446 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6291,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (1, 2), (1, 3), (3, 4), (5, 6), (5, 7), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 49, 25, 25, 25, 49, 25, 25],
  dualCuts := [(33, ((49 : ℚ) / (2 : ℚ))), (68, ((49 : ℚ) / (2 : ℚ))), (101, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2446_valid : lpqSparseCertificateCheck lpqOrder10Cert2446 = true := by
  decide +kernel

def lpqOrder10Cert2447 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6292,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (8, 9)],
  demands := [(0, 2), (2, 3), (2, 9), (4, 6), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2447_valid : lpqSparseCertificateCheck lpqOrder10Cert2447 = true := by
  decide +kernel

end Erdos23
