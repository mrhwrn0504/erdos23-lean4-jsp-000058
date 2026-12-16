module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0840 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2513,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0840_valid : lpqSparseCertificateCheck lpqOrder10Cert0840 = true := by
  decide +kernel

def lpqOrder10Cert0841 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2548,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (4, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0841_valid : lpqSparseCertificateCheck lpqOrder10Cert0841 = true := by
  decide +kernel

def lpqOrder10Cert0842 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2549,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(3, 5), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0842_valid : lpqSparseCertificateCheck lpqOrder10Cert0842 = true := by
  decide +kernel

def lpqOrder10Cert0843 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2550,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(0, 4), (0, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0843_valid : lpqSparseCertificateCheck lpqOrder10Cert0843 = true := by
  decide +kernel

def lpqOrder10Cert0844 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2551,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0844_valid : lpqSparseCertificateCheck lpqOrder10Cert0844 = true := by
  decide +kernel

def lpqOrder10Cert0845 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2561,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (3, 5), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(207, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0845_valid : lpqSparseCertificateCheck lpqOrder10Cert0845 = true := by
  decide +kernel

def lpqOrder10Cert0846 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2563,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(0, 4), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0846_valid : lpqSparseCertificateCheck lpqOrder10Cert0846 = true := by
  decide +kernel

def lpqOrder10Cert0847 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2565,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0847_valid : lpqSparseCertificateCheck lpqOrder10Cert0847 = true := by
  decide +kernel

def lpqOrder10Cert0848 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2567,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0848_valid : lpqSparseCertificateCheck lpqOrder10Cert0848 = true := by
  decide +kernel

def lpqOrder10Cert0849 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2570,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (3, 4), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(40, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0849_valid : lpqSparseCertificateCheck lpqOrder10Cert0849 = true := by
  decide +kernel

def lpqOrder10Cert0850 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2571,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(2, 5), (3, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0850_valid : lpqSparseCertificateCheck lpqOrder10Cert0850 = true := by
  decide +kernel

def lpqOrder10Cert0851 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2572,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0851_valid : lpqSparseCertificateCheck lpqOrder10Cert0851 = true := by
  decide +kernel

def lpqOrder10Cert0852 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2573,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0852_valid : lpqSparseCertificateCheck lpqOrder10Cert0852 = true := by
  decide +kernel

def lpqOrder10Cert0853 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2574,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (2, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0853_valid : lpqSparseCertificateCheck lpqOrder10Cert0853 = true := by
  decide +kernel

def lpqOrder10Cert0854 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2575,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (3, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0854_valid : lpqSparseCertificateCheck lpqOrder10Cert0854 = true := by
  decide +kernel

def lpqOrder10Cert0855 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2576,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0855_valid : lpqSparseCertificateCheck lpqOrder10Cert0855 = true := by
  decide +kernel

def lpqOrder10Cert0856 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2577,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0856_valid : lpqSparseCertificateCheck lpqOrder10Cert0856 = true := by
  decide +kernel

def lpqOrder10Cert0857 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2578,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 4), (0, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0857_valid : lpqSparseCertificateCheck lpqOrder10Cert0857 = true := by
  decide +kernel

def lpqOrder10Cert0858 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2579,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0858_valid : lpqSparseCertificateCheck lpqOrder10Cert0858 = true := by
  decide +kernel

def lpqOrder10Cert0859 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2589,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 9)],
  demands := [(0, 4), (0, 5), (4, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0859_valid : lpqSparseCertificateCheck lpqOrder10Cert0859 = true := by
  decide +kernel

def lpqOrder10Cert0860 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2590,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0860_valid : lpqSparseCertificateCheck lpqOrder10Cert0860 = true := by
  decide +kernel

def lpqOrder10Cert0861 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2591,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(0, 5), (4, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0861_valid : lpqSparseCertificateCheck lpqOrder10Cert0861 = true := by
  decide +kernel

def lpqOrder10Cert0862 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2592,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0862_valid : lpqSparseCertificateCheck lpqOrder10Cert0862 = true := by
  decide +kernel

def lpqOrder10Cert0863 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2594,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (6, 7), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0863_valid : lpqSparseCertificateCheck lpqOrder10Cert0863 = true := by
  decide +kernel

end Erdos23
