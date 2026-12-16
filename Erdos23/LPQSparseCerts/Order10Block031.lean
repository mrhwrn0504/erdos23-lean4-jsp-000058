module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0744 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2291,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0744_valid : lpqSparseCertificateCheck lpqOrder10Cert0744 = true := by
  decide +kernel

def lpqOrder10Cert0745 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2311,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0745_valid : lpqSparseCertificateCheck lpqOrder10Cert0745 = true := by
  decide +kernel

def lpqOrder10Cert0746 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2317,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (40, ((25 : ℚ) / (2 : ℚ))), (207, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0746_valid : lpqSparseCertificateCheck lpqOrder10Cert0746 = true := by
  decide +kernel

def lpqOrder10Cert0747 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2318,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 2), (0, 3), (0, 5), (1, 5), (2, 4), (3, 4), (4, 5), (6, 7), (6, 9), (8, 9)],
  weights := [25, 25, 49, 25, 25, 25, 49, 25, 49, 25],
  dualCuts := [(342, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0747_valid : lpqSparseCertificateCheck lpqOrder10Cert0747 = true := by
  decide +kernel

def lpqOrder10Cert0748 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2319,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 2), (0, 4), (2, 5), (3, 4), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(203, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0748_valid : lpqSparseCertificateCheck lpqOrder10Cert0748 = true := by
  decide +kernel

def lpqOrder10Cert0749 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2321,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (3, 4), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(40, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0749_valid : lpqSparseCertificateCheck lpqOrder10Cert0749 = true := by
  decide +kernel

def lpqOrder10Cert0750 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2322,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 1), (0, 2), (1, 5), (2, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(195, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0750_valid : lpqSparseCertificateCheck lpqOrder10Cert0750 = true := by
  decide +kernel

def lpqOrder10Cert0751 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2324,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (2, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0751_valid : lpqSparseCertificateCheck lpqOrder10Cert0751 = true := by
  decide +kernel

def lpqOrder10Cert0752 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2326,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0752_valid : lpqSparseCertificateCheck lpqOrder10Cert0752 = true := by
  decide +kernel

def lpqOrder10Cert0753 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2328,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0753_valid : lpqSparseCertificateCheck lpqOrder10Cert0753 = true := by
  decide +kernel

def lpqOrder10Cert0754 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2333,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  demands := [(0, 3), (3, 4), (3, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ))), (4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0754_valid : lpqSparseCertificateCheck lpqOrder10Cert0754 = true := by
  decide +kernel

def lpqOrder10Cert0755 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2334,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(2, 5), (3, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(40, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0755_valid : lpqSparseCertificateCheck lpqOrder10Cert0755 = true := by
  decide +kernel

def lpqOrder10Cert0756 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2335,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(3, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0756_valid : lpqSparseCertificateCheck lpqOrder10Cert0756 = true := by
  decide +kernel

def lpqOrder10Cert0757 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2336,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0757_valid : lpqSparseCertificateCheck lpqOrder10Cert0757 = true := by
  decide +kernel

def lpqOrder10Cert0758 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2337,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0758_valid : lpqSparseCertificateCheck lpqOrder10Cert0758 = true := by
  decide +kernel

def lpqOrder10Cert0759 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2338,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0759_valid : lpqSparseCertificateCheck lpqOrder10Cert0759 = true := by
  decide +kernel

def lpqOrder10Cert0760 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2339,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0760_valid : lpqSparseCertificateCheck lpqOrder10Cert0760 = true := by
  decide +kernel

def lpqOrder10Cert0761 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2356,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 5), (3, 4), (4, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(343, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0761_valid : lpqSparseCertificateCheck lpqOrder10Cert0761 = true := by
  decide +kernel

def lpqOrder10Cert0762 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2358,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0762_valid : lpqSparseCertificateCheck lpqOrder10Cert0762 = true := by
  decide +kernel

def lpqOrder10Cert0763 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2359,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (3, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0763_valid : lpqSparseCertificateCheck lpqOrder10Cert0763 = true := by
  decide +kernel

def lpqOrder10Cert0764 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2361,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0764_valid : lpqSparseCertificateCheck lpqOrder10Cert0764 = true := by
  decide +kernel

def lpqOrder10Cert0765 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2364,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(4, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0765_valid : lpqSparseCertificateCheck lpqOrder10Cert0765 = true := by
  decide +kernel

def lpqOrder10Cert0766 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2365,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0766_valid : lpqSparseCertificateCheck lpqOrder10Cert0766 = true := by
  decide +kernel

def lpqOrder10Cert0767 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2369,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0767_valid : lpqSparseCertificateCheck lpqOrder10Cert0767 = true := by
  decide +kernel

end Erdos23
