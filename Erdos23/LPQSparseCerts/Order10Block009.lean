module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0216 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 717,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0216_valid : lpqSparseCertificateCheck lpqOrder10Cert0216 = true := by
  decide +kernel

def lpqOrder10Cert0217 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 718,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 5), (0, 6), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0217_valid : lpqSparseCertificateCheck lpqOrder10Cert0217 = true := by
  decide +kernel

def lpqOrder10Cert0218 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 719,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 5), (1, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0218_valid : lpqSparseCertificateCheck lpqOrder10Cert0218 = true := by
  decide +kernel

def lpqOrder10Cert0219 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 720,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0219_valid : lpqSparseCertificateCheck lpqOrder10Cert0219 = true := by
  decide +kernel

def lpqOrder10Cert0220 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 727,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9)],
  demands := [(3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0220_valid : lpqSparseCertificateCheck lpqOrder10Cert0220 = true := by
  decide +kernel

def lpqOrder10Cert0221 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 728,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(4, 5), (4, 6)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0221_valid : lpqSparseCertificateCheck lpqOrder10Cert0221 = true := by
  decide +kernel

def lpqOrder10Cert0222 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 729,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(2, 5), (2, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0222_valid : lpqSparseCertificateCheck lpqOrder10Cert0222 = true := by
  decide +kernel

def lpqOrder10Cert0223 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 730,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0223_valid : lpqSparseCertificateCheck lpqOrder10Cert0223 = true := by
  decide +kernel

def lpqOrder10Cert0224 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 737,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9), (6, 9)],
  demands := [(0, 5), (0, 6), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (8, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 49, 49, 49, 49, 25],
  dualCuts := [(2, ((1 : ℚ) / (2 : ℚ))), (140, ((24 : ℚ) / (1 : ℚ))), (305, ((49 : ℚ) / (2 : ℚ))), (371, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0224_valid : lpqSparseCertificateCheck lpqOrder10Cert0224 = true := by
  decide +kernel

def lpqOrder10Cert0225 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 738,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(0, 5), (0, 6), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (4, 5), (4, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(2, ((24 : ℚ) / (1 : ℚ))), (308, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0225_valid : lpqSparseCertificateCheck lpqOrder10Cert0225 = true := by
  decide +kernel

def lpqOrder10Cert0226 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 739,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(0, 5), (0, 6), (1, 5), (1, 6), (2, 5), (2, 6), (4, 5), (4, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(304, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0226_valid : lpqSparseCertificateCheck lpqOrder10Cert0226 = true := by
  decide +kernel

def lpqOrder10Cert0227 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 740,
  edges := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(0, 5), (1, 5), (2, 3), (2, 4), (2, 5), (2, 6), (5, 6), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(2, ((24 : ℚ) / (1 : ℚ))), (16, ((24 : ℚ) / (1 : ℚ))), (32, ((1 : ℚ) / (2 : ℚ))), (156, ((1 : ℚ) / (2 : ℚ))), (444, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [(7, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((149 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0227_valid : lpqSparseCertificateCheck lpqOrder10Cert0227 = true := by
  decide +kernel

def lpqOrder10Cert0228 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 741,
  edges := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(0, 5), (1, 5), (2, 5), (5, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0228_valid : lpqSparseCertificateCheck lpqOrder10Cert0228 = true := by
  decide +kernel

def lpqOrder10Cert0229 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 742,
  edges := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0229_valid : lpqSparseCertificateCheck lpqOrder10Cert0229 = true := by
  decide +kernel

def lpqOrder10Cert0230 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 744,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(2, 3), (3, 9), (4, 8), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(132, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0230_valid : lpqSparseCertificateCheck lpqOrder10Cert0230 = true := by
  decide +kernel

def lpqOrder10Cert0231 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 745,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(4, 7), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0231_valid : lpqSparseCertificateCheck lpqOrder10Cert0231 = true := by
  decide +kernel

def lpqOrder10Cert0232 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 755,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0232_valid : lpqSparseCertificateCheck lpqOrder10Cert0232 = true := by
  decide +kernel

def lpqOrder10Cert0233 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 756,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (67, ((25 : ℚ) / (2 : ℚ))), (308, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0233_valid : lpqSparseCertificateCheck lpqOrder10Cert0233 = true := by
  decide +kernel

def lpqOrder10Cert0234 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 757,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(0, 5), (0, 6), (1, 5), (1, 6), (2, 4), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(306, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0234_valid : lpqSparseCertificateCheck lpqOrder10Cert0234 = true := by
  decide +kernel

def lpqOrder10Cert0235 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 758,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(1, 5), (1, 6), (2, 5), (2, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(48, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0235_valid : lpqSparseCertificateCheck lpqOrder10Cert0235 = true := by
  decide +kernel

def lpqOrder10Cert0236 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 759,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(8, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0236_valid : lpqSparseCertificateCheck lpqOrder10Cert0236 = true := by
  decide +kernel

def lpqOrder10Cert0237 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 760,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(0, 6), (1, 5), (2, 3), (2, 4), (2, 5), (2, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (4 : ℚ))), (18, ((25 : ℚ) / (4 : ℚ))), (32, ((25 : ℚ) / (4 : ℚ))), (34, ((25 : ℚ) / (4 : ℚ))), (444, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0237_valid : lpqSparseCertificateCheck lpqOrder10Cert0237 = true := by
  decide +kernel

def lpqOrder10Cert0238 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 761,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(1, 5), (2, 3), (2, 4), (2, 5), (2, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0238_valid : lpqSparseCertificateCheck lpqOrder10Cert0238 = true := by
  decide +kernel

def lpqOrder10Cert0239 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 762,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  demands := [(0, 6), (1, 5), (2, 5), (5, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0239_valid : lpqSparseCertificateCheck lpqOrder10Cert0239 = true := by
  decide +kernel

end Erdos23
