module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0192 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 660,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0192_valid : lpqSparseCertificateCheck lpqOrder10Cert0192 = true := by
  decide +kernel

def lpqOrder10Cert0193 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 667,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0193_valid : lpqSparseCertificateCheck lpqOrder10Cert0193 = true := by
  decide +kernel

def lpqOrder10Cert0194 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 668,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0194_valid : lpqSparseCertificateCheck lpqOrder10Cert0194 = true := by
  decide +kernel

def lpqOrder10Cert0195 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 669,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0195_valid : lpqSparseCertificateCheck lpqOrder10Cert0195 = true := by
  decide +kernel

def lpqOrder10Cert0196 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 670,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [(2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0196_valid : lpqSparseCertificateCheck lpqOrder10Cert0196 = true := by
  decide +kernel

def lpqOrder10Cert0197 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 671,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0197_valid : lpqSparseCertificateCheck lpqOrder10Cert0197 = true := by
  decide +kernel

def lpqOrder10Cert0198 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 673,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(3, 9), (4, 8), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0198_valid : lpqSparseCertificateCheck lpqOrder10Cert0198 = true := by
  decide +kernel

def lpqOrder10Cert0199 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 686,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9), (6, 9)],
  demands := [(1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (140, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0199_valid : lpqSparseCertificateCheck lpqOrder10Cert0199 = true := by
  decide +kernel

def lpqOrder10Cert0200 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 687,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9)],
  demands := [(0, 5), (0, 6), (1, 3), (1, 4), (2, 3), (2, 4), (3, 5), (3, 6), (4, 5), (4, 6), (8, 9)],
  weights := [25, 25, 25, 25, 25, 25, 49, 49, 49, 49, 25],
  dualCuts := [(371, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0200_valid : lpqSparseCertificateCheck lpqOrder10Cert0200 = true := by
  decide +kernel

def lpqOrder10Cert0201 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 688,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9)],
  demands := [(1, 3), (1, 4), (2, 3), (2, 4), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(140, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0201_valid : lpqSparseCertificateCheck lpqOrder10Cert0201 = true := by
  decide +kernel

def lpqOrder10Cert0202 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 689,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(0, 5), (0, 6), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (309, ((25 : ℚ) / (2 : ℚ))), (445, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0202_valid : lpqSparseCertificateCheck lpqOrder10Cert0202 = true := by
  decide +kernel

def lpqOrder10Cert0203 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 690,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (2 : ℚ))), (8, ((25 : ℚ) / (2 : ℚ))), (10, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0203_valid : lpqSparseCertificateCheck lpqOrder10Cert0203 = true := by
  decide +kernel

def lpqOrder10Cert0204 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 691,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(0, 5), (0, 6), (1, 4), (2, 4), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(371, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0204_valid : lpqSparseCertificateCheck lpqOrder10Cert0204 = true := by
  decide +kernel

def lpqOrder10Cert0205 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 692,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(1, 4), (2, 4), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0205_valid : lpqSparseCertificateCheck lpqOrder10Cert0205 = true := by
  decide +kernel

def lpqOrder10Cert0206 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 693,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0206_valid : lpqSparseCertificateCheck lpqOrder10Cert0206 = true := by
  decide +kernel

def lpqOrder10Cert0207 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 694,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0207_valid : lpqSparseCertificateCheck lpqOrder10Cert0207 = true := by
  decide +kernel

def lpqOrder10Cert0208 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 698,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9), (7, 8), (7, 9)],
  demands := [(3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0208_valid : lpqSparseCertificateCheck lpqOrder10Cert0208 = true := by
  decide +kernel

def lpqOrder10Cert0209 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 710,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9), (6, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (2 : ℚ))), (12, ((25 : ℚ) / (2 : ℚ))), (48, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0209_valid : lpqSparseCertificateCheck lpqOrder10Cert0209 = true := by
  decide +kernel

def lpqOrder10Cert0210 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 711,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9)],
  demands := [(1, 5), (1, 6), (2, 3), (2, 4), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(141, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0210_valid : lpqSparseCertificateCheck lpqOrder10Cert0210 = true := by
  decide +kernel

def lpqOrder10Cert0211 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 712,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9)],
  demands := [(2, 3), (2, 4), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0211_valid : lpqSparseCertificateCheck lpqOrder10Cert0211 = true := by
  decide +kernel

def lpqOrder10Cert0212 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 713,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (2 : ℚ))), (8, ((25 : ℚ) / (2 : ℚ))), (10, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0212_valid : lpqSparseCertificateCheck lpqOrder10Cert0212 = true := by
  decide +kernel

def lpqOrder10Cert0213 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 714,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(1, 5), (1, 6), (2, 4), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(48, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0213_valid : lpqSparseCertificateCheck lpqOrder10Cert0213 = true := by
  decide +kernel

def lpqOrder10Cert0214 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 715,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  demands := [(2, 4), (4, 5), (4, 6)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0214_valid : lpqSparseCertificateCheck lpqOrder10Cert0214 = true := by
  decide +kernel

def lpqOrder10Cert0215 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 716,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0215_valid : lpqSparseCertificateCheck lpqOrder10Cert0215 = true := by
  decide +kernel

end Erdos23
