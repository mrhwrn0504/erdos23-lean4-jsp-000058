module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3840 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10936,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3840_valid : lpqSparseCertificateCheck lpqOrder10Cert3840 = true := by
  decide +kernel

def lpqOrder10Cert3841 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10937,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3841_valid : lpqSparseCertificateCheck lpqOrder10Cert3841 = true := by
  decide +kernel

def lpqOrder10Cert3842 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10943,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(0, 1), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3842_valid : lpqSparseCertificateCheck lpqOrder10Cert3842 = true := by
  decide +kernel

def lpqOrder10Cert3843 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10944,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  demands := [(0, 3), (2, 3), (3, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(20, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3843_valid : lpqSparseCertificateCheck lpqOrder10Cert3843 = true := by
  decide +kernel

def lpqOrder10Cert3844 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10946,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3844_valid : lpqSparseCertificateCheck lpqOrder10Cert3844 = true := by
  decide +kernel

def lpqOrder10Cert3845 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10947,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  demands := [(0, 4), (1, 3), (1, 5), (3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (137, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3845_valid : lpqSparseCertificateCheck lpqOrder10Cert3845 = true := by
  decide +kernel

def lpqOrder10Cert3846 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10948,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (5, 9)],
  demands := [(0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (3, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(8, ((1 : ℚ) / (2 : ℚ))), (16, ((1 : ℚ) / (2 : ℚ))), (24, ((1 : ℚ) / (2 : ℚ))), (33, ((24 : ℚ) / (1 : ℚ))), (206, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3846_valid : lpqSparseCertificateCheck lpqOrder10Cert3846 = true := by
  decide +kernel

def lpqOrder10Cert3847 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10949,
  edges := [(0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 9)],
  demands := [(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (4, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (478, ((73 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((123 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3847_valid : lpqSparseCertificateCheck lpqOrder10Cert3847 = true := by
  decide +kernel

def lpqOrder10Cert3848 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10950,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (2, 6), (3, 7), (4, 9), (5, 8), (6, 8), (7, 8), (8, 9)],
  demands := [(0, 3), (1, 2), (1, 4), (2, 3), (2, 4), (3, 4)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (2 : ℚ))), (8, ((25 : ℚ) / (2 : ℚ))), (69, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3848_valid : lpqSparseCertificateCheck lpqOrder10Cert3848 = true := by
  decide +kernel

def lpqOrder10Cert3849 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10960,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(0, 3), (1, 2), (1, 4), (5, 8), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(85, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3849_valid : lpqSparseCertificateCheck lpqOrder10Cert3849 = true := by
  decide +kernel

def lpqOrder10Cert3850 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10966,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 1), (0, 3), (2, 3), (5, 6), (5, 7), (5, 9), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(357, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3850_valid : lpqSparseCertificateCheck lpqOrder10Cert3850 = true := by
  decide +kernel

def lpqOrder10Cert3851 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10968,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3851_valid : lpqSparseCertificateCheck lpqOrder10Cert3851 = true := by
  decide +kernel

def lpqOrder10Cert3852 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10969,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(1, 2), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3852_valid : lpqSparseCertificateCheck lpqOrder10Cert3852 = true := by
  decide +kernel

def lpqOrder10Cert3853 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10971,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(1, 2), (1, 4), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(85, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3853_valid : lpqSparseCertificateCheck lpqOrder10Cert3853 = true := by
  decide +kernel

def lpqOrder10Cert3854 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10972,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (2, 3), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3854_valid : lpqSparseCertificateCheck lpqOrder10Cert3854 = true := by
  decide +kernel

def lpqOrder10Cert3855 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10973,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3855_valid : lpqSparseCertificateCheck lpqOrder10Cert3855 = true := by
  decide +kernel

def lpqOrder10Cert3856 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10974,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(6, 7), (7, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3856_valid : lpqSparseCertificateCheck lpqOrder10Cert3856 = true := by
  decide +kernel

def lpqOrder10Cert3857 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10977,
  edges := [(0, 4), (0, 7), (1, 5), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3857_valid : lpqSparseCertificateCheck lpqOrder10Cert3857 = true := by
  decide +kernel

def lpqOrder10Cert3858 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10978,
  edges := [(0, 4), (0, 7), (1, 5), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 8), (7, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3858_valid : lpqSparseCertificateCheck lpqOrder10Cert3858 = true := by
  decide +kernel

def lpqOrder10Cert3859 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11001,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  demands := [(1, 3), (3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3859_valid : lpqSparseCertificateCheck lpqOrder10Cert3859 = true := by
  decide +kernel

def lpqOrder10Cert3860 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11008,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3860_valid : lpqSparseCertificateCheck lpqOrder10Cert3860 = true := by
  decide +kernel

def lpqOrder10Cert3861 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11010,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3861_valid : lpqSparseCertificateCheck lpqOrder10Cert3861 = true := by
  decide +kernel

def lpqOrder10Cert3862 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11011,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(3, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3862_valid : lpqSparseCertificateCheck lpqOrder10Cert3862 = true := by
  decide +kernel

def lpqOrder10Cert3863 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11012,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3863_valid : lpqSparseCertificateCheck lpqOrder10Cert3863 = true := by
  decide +kernel

end Erdos23
