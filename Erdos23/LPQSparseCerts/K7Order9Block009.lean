module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK7Order9Cert0216 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 559,
  edges := [(0, 5), (1, 4), (2, 3), (2, 7), (2, 8), (3, 6), (4, 6), (5, 6)],
  demands := [(0, 1), (0, 2), (1, 2), (4, 7), (4, 8), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (2 : ℚ))), (194, ((25 : ℚ) / (2 : ℚ))), (239, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqK7Order9Cert0216_valid : lpqSparseCertificateCheck lpqK7Order9Cert0216 = true := by
  decide +kernel

def lpqK7Order9Cert0217 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 561,
  edges := [(0, 5), (1, 4), (2, 3), (3, 7), (3, 8), (4, 6), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 1), (0, 3), (1, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ))), (239, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0217_valid : lpqSparseCertificateCheck lpqK7Order9Cert0217 = true := by
  decide +kernel

def lpqK7Order9Cert0218 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 564,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (2, 3), (3, 5), (4, 5), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 1), (0, 2), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0218_valid : lpqSparseCertificateCheck lpqK7Order9Cert0218 = true := by
  decide +kernel

def lpqK7Order9Cert0219 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 565,
  edges := [(0, 6), (1, 5), (2, 3), (3, 4), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 2), (1, 3), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(6, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0219_valid : lpqSparseCertificateCheck lpqK7Order9Cert0219 = true := by
  decide +kernel

def lpqK7Order9Cert0220 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 567,
  edges := [(0, 5), (1, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 6), (3, 7), (3, 8)],
  demands := [(0, 1), (0, 3), (1, 2), (4, 5)],
  weights := [49, 25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ))), (239, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0220_valid : lpqSparseCertificateCheck lpqK7Order9Cert0220 = true := by
  decide +kernel

def lpqK7Order9Cert0221 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 568,
  edges := [(0, 5), (1, 3), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 1), (1, 2)],
  weights := [25, 25],
  dualCuts := [(5, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0221_valid : lpqSparseCertificateCheck lpqK7Order9Cert0221 = true := by
  decide +kernel

def lpqK7Order9Cert0222 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 572,
  edges := [(0, 3), (1, 2), (2, 4), (2, 5), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0222_valid : lpqSparseCertificateCheck lpqK7Order9Cert0222 = true := by
  decide +kernel

def lpqK7Order9Cert0223 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 579,
  edges := [(0, 6), (1, 3), (2, 5), (2, 6), (3, 5), (4, 5), (4, 6), (4, 7), (4, 8)],
  demands := [(0, 3), (1, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(5, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0223_valid : lpqSparseCertificateCheck lpqK7Order9Cert0223 = true := by
  decide +kernel

def lpqK7Order9Cert0224 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 580,
  edges := [(0, 6), (1, 5), (1, 7), (1, 8), (2, 4), (2, 6), (3, 4), (3, 5)],
  demands := [(0, 1), (0, 3), (1, 2), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  weights := [49, 25, 25, 25, 25, 25, 49, 49],
  dualCuts := [(213, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0224_valid : lpqSparseCertificateCheck lpqK7Order9Cert0224 = true := by
  decide +kernel

def lpqK7Order9Cert0225 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 581,
  edges := [(0, 6), (1, 4), (1, 6), (2, 3), (2, 5), (3, 4), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 3), (4, 7), (4, 8)],
  weights := [25, 25, 25],
  dualCuts := [(214, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0225_valid : lpqSparseCertificateCheck lpqK7Order9Cert0225 = true := by
  decide +kernel

def lpqK7Order9Cert0226 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 582,
  edges := [(0, 4), (1, 4), (1, 6), (2, 3), (2, 6), (3, 5), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 2), (0, 5), (3, 4), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(246, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0226_valid : lpqSparseCertificateCheck lpqK7Order9Cert0226 = true := by
  decide +kernel

def lpqK7Order9Cert0227 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 583,
  edges := [(0, 5), (1, 4), (1, 5), (2, 3), (2, 6), (3, 4), (4, 6), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0227_valid : lpqSparseCertificateCheck lpqK7Order9Cert0227 = true := by
  decide +kernel

def lpqK7Order9Cert0228 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 594,
  edges := [(0, 6), (1, 5), (1, 6), (2, 3), (2, 4), (3, 5), (3, 7), (3, 8), (4, 5), (4, 6)],
  demands := [(0, 3), (6, 7), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(223, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0228_valid : lpqSparseCertificateCheck lpqK7Order9Cert0228 = true := by
  decide +kernel

def lpqK7Order9Cert0229 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 595,
  edges := [(0, 6), (1, 4), (1, 6), (2, 3), (2, 5), (3, 4), (3, 6), (4, 5), (5, 6), (5, 7), (5, 8)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0229_valid : lpqSparseCertificateCheck lpqK7Order9Cert0229 = true := by
  decide +kernel

def lpqK7Order9Cert0230 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 606,
  edges := [(0, 8), (1, 7), (2, 6), (3, 7), (3, 8), (4, 5), (4, 8), (5, 6)],
  demands := [(0, 1), (0, 6), (1, 4), (1, 6), (2, 7), (2, 8), (3, 6), (5, 7)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(58, ((25 : ℚ) / (1 : ℚ))), (65, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0230_valid : lpqSparseCertificateCheck lpqK7Order9Cert0230 = true := by
  decide +kernel

def lpqK7Order9Cert0231 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 607,
  edges := [(0, 8), (1, 7), (2, 6), (3, 6), (3, 8), (4, 5), (4, 8), (5, 7), (7, 8)],
  demands := [(0, 2), (1, 6), (2, 4), (2, 7), (5, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0231_valid : lpqSparseCertificateCheck lpqK7Order9Cert0231 = true := by
  decide +kernel

def lpqK7Order9Cert0232 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 609,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 4), (4, 6), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 1), (0, 4), (2, 3), (3, 7), (3, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(45, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0232_valid : lpqSparseCertificateCheck lpqK7Order9Cert0232 = true := by
  decide +kernel

def lpqK7Order9Cert0233 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 610,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 4), (3, 6), (4, 5), (6, 7), (6, 8)],
  demands := [(0, 2), (0, 4), (1, 5), (2, 6), (5, 7), (5, 8)],
  weights := [49, 25, 25, 25, 25, 25],
  dualCuts := [(26, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0233_valid : lpqSparseCertificateCheck lpqK7Order9Cert0233 = true := by
  decide +kernel

def lpqK7Order9Cert0234 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 611,
  edges := [(0, 7), (0, 8), (1, 6), (2, 5), (3, 4), (3, 6), (4, 5), (5, 6), (6, 7), (6, 8)],
  demands := [(0, 2), (0, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0234_valid : lpqSparseCertificateCheck lpqK7Order9Cert0234 = true := by
  decide +kernel

def lpqK7Order9Cert0235 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 619,
  edges := [(0, 6), (1, 5), (2, 4), (3, 6), (3, 7), (3, 8), (4, 5), (5, 6)],
  demands := [(0, 2), (1, 7), (1, 8), (2, 3), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(27, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0235_valid : lpqSparseCertificateCheck lpqK7Order9Cert0235 = true := by
  decide +kernel

def lpqK7Order9Cert0236 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 620,
  edges := [(0, 6), (1, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 6), (4, 5)],
  demands := [(0, 5), (1, 6), (1, 7), (1, 8), (2, 5), (4, 7), (4, 8)],
  weights := [25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(25, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0236_valid : lpqSparseCertificateCheck lpqK7Order9Cert0236 = true := by
  decide +kernel

def lpqK7Order9Cert0237 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 621,
  edges := [(0, 6), (1, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 6), (4, 5), (5, 6)],
  demands := [(1, 7), (1, 8), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(194, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0237_valid : lpqSparseCertificateCheck lpqK7Order9Cert0237 = true := by
  decide +kernel

def lpqK7Order9Cert0238 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 626,
  edges := [(0, 8), (1, 7), (2, 6), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (5, 8), (6, 8)],
  demands := [(0, 1), (1, 6), (2, 7)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0238_valid : lpqSparseCertificateCheck lpqK7Order9Cert0238 = true := by
  decide +kernel

def lpqK7Order9Cert0239 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 627,
  edges := [(0, 6), (1, 5), (2, 4), (2, 7), (2, 8), (3, 4), (3, 6), (5, 6), (5, 7), (5, 8)],
  demands := [(0, 2), (1, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0239_valid : lpqSparseCertificateCheck lpqK7Order9Cert0239 = true := by
  decide +kernel

end Erdos23
