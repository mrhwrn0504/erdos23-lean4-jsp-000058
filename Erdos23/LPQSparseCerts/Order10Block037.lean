module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0888 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2655,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(6, 9), (7, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0888_valid : lpqSparseCertificateCheck lpqOrder10Cert0888 = true := by
  decide +kernel

def lpqOrder10Cert0889 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2660,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (3, 7), (4, 9), (5, 9), (7, 9)],
  demands := [(1, 4), (1, 5), (1, 7), (2, 6), (2, 8), (3, 6), (3, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(350, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0889_valid : lpqSparseCertificateCheck lpqOrder10Cert0889 = true := by
  decide +kernel

def lpqOrder10Cert0890 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2661,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (8, 9)],
  demands := [(4, 6), (4, 7), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0890_valid : lpqSparseCertificateCheck lpqOrder10Cert0890 = true := by
  decide +kernel

def lpqOrder10Cert0891 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2665,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0891_valid : lpqSparseCertificateCheck lpqOrder10Cert0891 = true := by
  decide +kernel

def lpqOrder10Cert0892 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2666,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0892_valid : lpqSparseCertificateCheck lpqOrder10Cert0892 = true := by
  decide +kernel

def lpqOrder10Cert0893 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2667,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0893_valid : lpqSparseCertificateCheck lpqOrder10Cert0893 = true := by
  decide +kernel

def lpqOrder10Cert0894 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2672,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(2, 9), (3, 9), (4, 8), (5, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0894_valid : lpqSparseCertificateCheck lpqOrder10Cert0894 = true := by
  decide +kernel

def lpqOrder10Cert0895 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2675,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0895_valid : lpqSparseCertificateCheck lpqOrder10Cert0895 = true := by
  decide +kernel

def lpqOrder10Cert0896 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2682,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (3, 4), (3, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0896_valid : lpqSparseCertificateCheck lpqOrder10Cert0896 = true := by
  decide +kernel

def lpqOrder10Cert0897 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2684,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (4, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(8, ((24 : ℚ) / (1 : ℚ))), (414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0897_valid : lpqSparseCertificateCheck lpqOrder10Cert0897 = true := by
  decide +kernel

def lpqOrder10Cert0898 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2685,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (1, 4), (4, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(136, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0898_valid : lpqSparseCertificateCheck lpqOrder10Cert0898 = true := by
  decide +kernel

def lpqOrder10Cert0899 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2687,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0899_valid : lpqSparseCertificateCheck lpqOrder10Cert0899 = true := by
  decide +kernel

def lpqOrder10Cert0900 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2688,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(6, 8), (7, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0900_valid : lpqSparseCertificateCheck lpqOrder10Cert0900 = true := by
  decide +kernel

def lpqOrder10Cert0901 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2689,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (4, 8), (5, 8)],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(156, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0901_valid : lpqSparseCertificateCheck lpqOrder10Cert0901 = true := by
  decide +kernel

def lpqOrder10Cert0902 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2692,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0902_valid : lpqSparseCertificateCheck lpqOrder10Cert0902 = true := by
  decide +kernel

def lpqOrder10Cert0903 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2693,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0903_valid : lpqSparseCertificateCheck lpqOrder10Cert0903 = true := by
  decide +kernel

def lpqOrder10Cert0904 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2694,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0904_valid : lpqSparseCertificateCheck lpqOrder10Cert0904 = true := by
  decide +kernel

def lpqOrder10Cert0905 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2695,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0905_valid : lpqSparseCertificateCheck lpqOrder10Cert0905 = true := by
  decide +kernel

def lpqOrder10Cert0906 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2696,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0906_valid : lpqSparseCertificateCheck lpqOrder10Cert0906 = true := by
  decide +kernel

def lpqOrder10Cert0907 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2706,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0907_valid : lpqSparseCertificateCheck lpqOrder10Cert0907 = true := by
  decide +kernel

def lpqOrder10Cert0908 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2707,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0908_valid : lpqSparseCertificateCheck lpqOrder10Cert0908 = true := by
  decide +kernel

def lpqOrder10Cert0909 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2711,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0909_valid : lpqSparseCertificateCheck lpqOrder10Cert0909 = true := by
  decide +kernel

def lpqOrder10Cert0910 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2712,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0910_valid : lpqSparseCertificateCheck lpqOrder10Cert0910 = true := by
  decide +kernel

def lpqOrder10Cert0911 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2713,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0911_valid : lpqSparseCertificateCheck lpqOrder10Cert0911 = true := by
  decide +kernel

end Erdos23
