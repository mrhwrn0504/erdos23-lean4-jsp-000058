module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2304 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5765,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (2, 9), (3, 8), (4, 9), (5, 8), (6, 8)],
  demands := [(0, 4), (1, 4), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(266, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2304_valid : lpqSparseCertificateCheck lpqOrder10Cert2304 = true := by
  decide +kernel

def lpqOrder10Cert2305 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5766,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8)],
  demands := [(0, 9), (1, 9), (2, 8), (2, 9), (3, 7), (4, 7)],
  weights := [25, 25, 25, 49, 25, 25],
  dualCuts := [(396, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2305_valid : lpqSparseCertificateCheck lpqOrder10Cert2305 = true := by
  decide +kernel

def lpqOrder10Cert2306 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5770,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 7), (4, 8), (5, 9)],
  demands := [(0, 2), (0, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2306_valid : lpqSparseCertificateCheck lpqOrder10Cert2306 = true := by
  decide +kernel

def lpqOrder10Cert2307 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5771,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2307_valid : lpqSparseCertificateCheck lpqOrder10Cert2307 = true := by
  decide +kernel

def lpqOrder10Cert2308 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5775,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (8, 9)],
  weights := [25, 25, 25, 25, 25, 49, 49, 25],
  dualCuts := [(4, ((24 : ℚ) / (1 : ℚ))), (135, ((1 : ℚ) / (1 : ℚ))), (280, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2308_valid : lpqSparseCertificateCheck lpqOrder10Cert2308 = true := by
  decide +kernel

def lpqOrder10Cert2309 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5777,
  edges := [(0, 5), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (8, 9)],
  demands := [(0, 6), (1, 7), (2, 6), (3, 6), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(313, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2309_valid : lpqSparseCertificateCheck lpqOrder10Cert2309 = true := by
  decide +kernel

def lpqOrder10Cert2310 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5778,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (2, 9), (3, 8), (4, 9), (5, 8), (6, 8), (7, 8)],
  demands := [(0, 4), (1, 4), (3, 9), (4, 8), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2310_valid : lpqSparseCertificateCheck lpqOrder10Cert2310 = true := by
  decide +kernel

def lpqOrder10Cert2311 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5779,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 8)],
  demands := [(0, 9), (1, 9), (2, 9)],
  weights := [25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2311_valid : lpqSparseCertificateCheck lpqOrder10Cert2311 = true := by
  decide +kernel

def lpqOrder10Cert2312 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5781,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 9)],
  demands := [(0, 3), (0, 4), (1, 3), (1, 4), (3, 4), (5, 6), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (68, ((25 : ℚ) / (2 : ℚ))), (264, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2312_valid : lpqSparseCertificateCheck lpqOrder10Cert2312 = true := by
  decide +kernel

def lpqOrder10Cert2313 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5783,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 9)],
  demands := [(0, 3), (0, 4), (1, 3), (1, 4), (2, 4), (5, 6), (5, 7), (5, 9), (6, 7), (6, 9), (8, 9)],
  weights := [25, 49, 25, 49, 25, 25, 25, 49, 25, 49, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (332, ((73 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((123 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2313_valid : lpqSparseCertificateCheck lpqOrder10Cert2313 = true := by
  decide +kernel

def lpqOrder10Cert2314 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5785,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 4), (1, 4), (3, 4), (5, 6), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (4 : ℚ))), (231, ((25 : ℚ) / (4 : ℚ))), (296, ((25 : ℚ) / (4 : ℚ))), (330, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (4 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2314_valid : lpqSparseCertificateCheck lpqOrder10Cert2314 = true := by
  decide +kernel

def lpqOrder10Cert2315 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5788,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (1, 3), (5, 6), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (324, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2315_valid : lpqSparseCertificateCheck lpqOrder10Cert2315 = true := by
  decide +kernel

def lpqOrder10Cert2316 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5791,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2316_valid : lpqSparseCertificateCheck lpqOrder10Cert2316 = true := by
  decide +kernel

def lpqOrder10Cert2317 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5792,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (3, 7), (4, 8), (5, 9)],
  demands := [(0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (2, 5), (3, 4), (3, 5), (4, 5), (6, 7), (7, 9)],
  weights := [25, 25, 49, 25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (8, ((1 : ℚ) / (2 : ℚ))), (68, ((24 : ℚ) / (1 : ℚ))), (70, ((1 : ℚ) / (2 : ℚ))), (206, ((12 : ℚ) / (1 : ℚ))), (272, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((62 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2317_valid : lpqSparseCertificateCheck lpqOrder10Cert2317 = true := by
  decide +kernel

def lpqOrder10Cert2318 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5796,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (4, 9), (7, 8), (8, 9)],
  demands := [(2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (70, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2318_valid : lpqSparseCertificateCheck lpqOrder10Cert2318 = true := by
  decide +kernel

def lpqOrder10Cert2319 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5797,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 9)],
  demands := [(0, 3), (1, 3), (1, 4), (3, 4), (5, 6), (5, 7), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ))), (68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2319_valid : lpqSparseCertificateCheck lpqOrder10Cert2319 = true := by
  decide +kernel

def lpqOrder10Cert2320 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5799,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(1, 4), (3, 4), (5, 6), (5, 7), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (68, ((25 : ℚ) / (2 : ℚ))), (231, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2320_valid : lpqSparseCertificateCheck lpqOrder10Cert2320 = true := by
  decide +kernel

def lpqOrder10Cert2321 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5800,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (1, 3), (3, 4), (5, 6), (5, 7), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ))), (68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2321_valid : lpqSparseCertificateCheck lpqOrder10Cert2321 = true := by
  decide +kernel

def lpqOrder10Cert2322 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5801,
  edges := [(0, 5), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 3), (1, 2), (5, 6), (5, 7), (5, 9), (6, 7), (6, 8)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(33, ((49 : ℚ) / (2 : ℚ))), (462, ((1 : ℚ) / (2 : ℚ))), (495, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2322_valid : lpqSparseCertificateCheck lpqOrder10Cert2322 = true := by
  decide +kernel

def lpqOrder10Cert2323 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5802,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 2), (5, 6), (5, 7), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2323_valid : lpqSparseCertificateCheck lpqOrder10Cert2323 = true := by
  decide +kernel

def lpqOrder10Cert2324 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5804,
  edges := [(0, 5), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 3), (5, 6), (5, 7), (5, 9), (6, 7), (6, 8)],
  weights := [25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(32, ((24 : ℚ) / (1 : ℚ))), (33, ((1 : ℚ) / (2 : ℚ))), (462, ((1 : ℚ) / (2 : ℚ))), (495, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2324_valid : lpqSparseCertificateCheck lpqOrder10Cert2324 = true := by
  decide +kernel

def lpqOrder10Cert2325 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5805,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2325_valid : lpqSparseCertificateCheck lpqOrder10Cert2325 = true := by
  decide +kernel

def lpqOrder10Cert2326 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5818,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (1, 2), (1, 5), (2, 3), (2, 4), (2, 5), (4, 5), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(8, ((1 : ℚ) / (1 : ℚ))), (16, ((1 : ℚ) / (1 : ℚ))), (66, ((24 : ℚ) / (1 : ℚ))), (141, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2326_valid : lpqSparseCertificateCheck lpqOrder10Cert2326 = true := by
  decide +kernel

def lpqOrder10Cert2327 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5822,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 2), (1, 5), (2, 3), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2327_valid : lpqSparseCertificateCheck lpqOrder10Cert2327 = true := by
  decide +kernel

end Erdos23
