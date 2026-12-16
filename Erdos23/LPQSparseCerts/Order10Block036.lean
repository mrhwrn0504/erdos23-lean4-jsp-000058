module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0864 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2596,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0864_valid : lpqSparseCertificateCheck lpqOrder10Cert0864 = true := by
  decide +kernel

def lpqOrder10Cert0865 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2597,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(4, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0865_valid : lpqSparseCertificateCheck lpqOrder10Cert0865 = true := by
  decide +kernel

def lpqOrder10Cert0866 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2598,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  demands := [(0, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0866_valid : lpqSparseCertificateCheck lpqOrder10Cert0866 = true := by
  decide +kernel

def lpqOrder10Cert0867 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2599,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0867_valid : lpqSparseCertificateCheck lpqOrder10Cert0867 = true := by
  decide +kernel

def lpqOrder10Cert0868 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2600,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0868_valid : lpqSparseCertificateCheck lpqOrder10Cert0868 = true := by
  decide +kernel

def lpqOrder10Cert0869 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2605,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0869_valid : lpqSparseCertificateCheck lpqOrder10Cert0869 = true := by
  decide +kernel

def lpqOrder10Cert0870 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2606,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 4), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0870_valid : lpqSparseCertificateCheck lpqOrder10Cert0870 = true := by
  decide +kernel

def lpqOrder10Cert0871 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2608,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0871_valid : lpqSparseCertificateCheck lpqOrder10Cert0871 = true := by
  decide +kernel

def lpqOrder10Cert0872 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2609,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0872_valid : lpqSparseCertificateCheck lpqOrder10Cert0872 = true := by
  decide +kernel

def lpqOrder10Cert0873 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2612,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0873_valid : lpqSparseCertificateCheck lpqOrder10Cert0873 = true := by
  decide +kernel

def lpqOrder10Cert0874 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2613,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0874_valid : lpqSparseCertificateCheck lpqOrder10Cert0874 = true := by
  decide +kernel

def lpqOrder10Cert0875 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2617,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0875_valid : lpqSparseCertificateCheck lpqOrder10Cert0875 = true := by
  decide +kernel

def lpqOrder10Cert0876 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2618,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0876_valid : lpqSparseCertificateCheck lpqOrder10Cert0876 = true := by
  decide +kernel

def lpqOrder10Cert0877 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2621,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0877_valid : lpqSparseCertificateCheck lpqOrder10Cert0877 = true := by
  decide +kernel

def lpqOrder10Cert0878 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2627,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0878_valid : lpqSparseCertificateCheck lpqOrder10Cert0878 = true := by
  decide +kernel

def lpqOrder10Cert0879 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2628,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0879_valid : lpqSparseCertificateCheck lpqOrder10Cert0879 = true := by
  decide +kernel

def lpqOrder10Cert0880 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2629,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0880_valid : lpqSparseCertificateCheck lpqOrder10Cert0880 = true := by
  decide +kernel

def lpqOrder10Cert0881 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2633,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  demands := [(0, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0881_valid : lpqSparseCertificateCheck lpqOrder10Cert0881 = true := by
  decide +kernel

def lpqOrder10Cert0882 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2635,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0882_valid : lpqSparseCertificateCheck lpqOrder10Cert0882 = true := by
  decide +kernel

def lpqOrder10Cert0883 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2636,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0883_valid : lpqSparseCertificateCheck lpqOrder10Cert0883 = true := by
  decide +kernel

def lpqOrder10Cert0884 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2638,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0884_valid : lpqSparseCertificateCheck lpqOrder10Cert0884 = true := by
  decide +kernel

def lpqOrder10Cert0885 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2651,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (3, 5), (4, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(274, ((25 : ℚ) / (1 : ℚ))), (414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0885_valid : lpqSparseCertificateCheck lpqOrder10Cert0885 = true := by
  decide +kernel

def lpqOrder10Cert0886 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2652,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 5), (3, 5), (4, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0886_valid : lpqSparseCertificateCheck lpqOrder10Cert0886 = true := by
  decide +kernel

def lpqOrder10Cert0887 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2654,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0887_valid : lpqSparseCertificateCheck lpqOrder10Cert0887 = true := by
  decide +kernel

end Erdos23
