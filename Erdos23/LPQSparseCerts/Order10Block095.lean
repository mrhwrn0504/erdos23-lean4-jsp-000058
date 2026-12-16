module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2280 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5686,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(3, 9), (4, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2280_valid : lpqSparseCertificateCheck lpqOrder10Cert2280 = true := by
  decide +kernel

def lpqOrder10Cert2281 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5687,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 9)],
  demands := [(2, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2281_valid : lpqSparseCertificateCheck lpqOrder10Cert2281 = true := by
  decide +kernel

def lpqOrder10Cert2282 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5696,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9)],
  demands := [(0, 4), (1, 4), (3, 4), (5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2282_valid : lpqSparseCertificateCheck lpqOrder10Cert2282 = true := by
  decide +kernel

def lpqOrder10Cert2283 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5697,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8)],
  demands := [(2, 4), (5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (258, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2283_valid : lpqSparseCertificateCheck lpqOrder10Cert2283 = true := by
  decide +kernel

def lpqOrder10Cert2284 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5698,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8)],
  demands := [(1, 3), (1, 4), (5, 6), (5, 9), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2284_valid : lpqSparseCertificateCheck lpqOrder10Cert2284 = true := by
  decide +kernel

def lpqOrder10Cert2285 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5699,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8)],
  demands := [(5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2285_valid : lpqSparseCertificateCheck lpqOrder10Cert2285 = true := by
  decide +kernel

def lpqOrder10Cert2286 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5713,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 1), (1, 4), (2, 4), (5, 6), (5, 8), (6, 7), (6, 9)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(163, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2286_valid : lpqSparseCertificateCheck lpqOrder10Cert2286 = true := by
  decide +kernel

def lpqOrder10Cert2287 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5716,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 9), (5, 8), (6, 8), (7, 9)],
  demands := [(2, 8), (4, 5), (4, 6)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2287_valid : lpqSparseCertificateCheck lpqOrder10Cert2287 = true := by
  decide +kernel

def lpqOrder10Cert2288 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5719,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 9), (5, 8), (6, 8), (7, 8), (7, 9)],
  demands := [(4, 5), (4, 6)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2288_valid : lpqSparseCertificateCheck lpqOrder10Cert2288 = true := by
  decide +kernel

def lpqOrder10Cert2289 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5725,
  edges := [(0, 5), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 3), (1, 3), (3, 4), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(198, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2289_valid : lpqSparseCertificateCheck lpqOrder10Cert2289 = true := by
  decide +kernel

def lpqOrder10Cert2290 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5728,
  edges := [(0, 5), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2290_valid : lpqSparseCertificateCheck lpqOrder10Cert2290 = true := by
  decide +kernel

def lpqOrder10Cert2291 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5732,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(1, 3), (3, 4), (5, 6), (5, 7), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (33, ((25 : ℚ) / (2 : ℚ))), (198, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2291_valid : lpqSparseCertificateCheck lpqOrder10Cert2291 = true := by
  decide +kernel

def lpqOrder10Cert2292 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5734,
  edges := [(0, 5), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 1), (0, 4), (5, 6), (5, 7), (5, 9), (6, 7), (6, 8)],
  weights := [25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ))), (495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2292_valid : lpqSparseCertificateCheck lpqOrder10Cert2292 = true := by
  decide +kernel

def lpqOrder10Cert2293 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5735,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 6), (5, 7), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2293_valid : lpqSparseCertificateCheck lpqOrder10Cert2293 = true := by
  decide +kernel

def lpqOrder10Cert2294 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5743,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (1, 2), (2, 3), (2, 4), (5, 6), (5, 8), (6, 7), (6, 9), (7, 8)],
  weights := [25, 49, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(33, ((24 : ℚ) / (1 : ℚ))), (429, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(7, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2294_valid : lpqSparseCertificateCheck lpqOrder10Cert2294 = true := by
  decide +kernel

def lpqOrder10Cert2295 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5747,
  edges := [(0, 5), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (7, 9)],
  demands := [(0, 6), (1, 8), (2, 6), (3, 6), (4, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(41, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2295_valid : lpqSparseCertificateCheck lpqOrder10Cert2295 = true := by
  decide +kernel

def lpqOrder10Cert2296 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5748,
  edges := [(0, 5), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (7, 9), (8, 9)],
  demands := [(0, 6), (2, 6), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2296_valid : lpqSparseCertificateCheck lpqOrder10Cert2296 = true := by
  decide +kernel

def lpqOrder10Cert2297 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5750,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2297_valid : lpqSparseCertificateCheck lpqOrder10Cert2297 = true := by
  decide +kernel

def lpqOrder10Cert2298 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5755,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9)],
  demands := [(0, 1), (0, 3), (0, 4), (3, 4), (5, 6), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(431, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ))), (4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2298_valid : lpqSparseCertificateCheck lpqOrder10Cert2298 = true := by
  decide +kernel

def lpqOrder10Cert2299 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5756,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(2, 3), (2, 4), (5, 6), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (2 : ℚ))), (268, ((25 : ℚ) / (2 : ℚ))), (429, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2299_valid : lpqSparseCertificateCheck lpqOrder10Cert2299 = true := by
  decide +kernel

def lpqOrder10Cert2300 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5757,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 4), (2, 4), (5, 6), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2300_valid : lpqSparseCertificateCheck lpqOrder10Cert2300 = true := by
  decide +kernel

def lpqOrder10Cert2301 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5758,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 3), (1, 4), (5, 6), (5, 9), (6, 8), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(16, ((1 : ℚ) / (2 : ℚ))), (33, ((49 : ℚ) / (2 : ℚ))), (396, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [(6, ((1 : ℚ) / (2 : ℚ)))],
  recordedValue := ((149 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2301_valid : lpqSparseCertificateCheck lpqOrder10Cert2301 = true := by
  decide +kernel

def lpqOrder10Cert2302 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5759,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (256, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2302_valid : lpqSparseCertificateCheck lpqOrder10Cert2302 = true := by
  decide +kernel

def lpqOrder10Cert2303 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5760,
  edges := [(0, 5), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (5, 7)],
  weights := [25, 49, 25, 49, 25, 49, 25, 49, 25, 25],
  dualCuts := [(313, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2303_valid : lpqSparseCertificateCheck lpqOrder10Cert2303 = true := by
  decide +kernel

end Erdos23
