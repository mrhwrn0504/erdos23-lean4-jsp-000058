module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert1008 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2937,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (1, 5), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1008_valid : lpqSparseCertificateCheck lpqOrder10Cert1008 = true := by
  decide +kernel

def lpqOrder10Cert1009 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2939,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (66, ((25 : ℚ) / (2 : ℚ))), (412, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1009_valid : lpqSparseCertificateCheck lpqOrder10Cert1009 = true := by
  decide +kernel

def lpqOrder10Cert1010 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2940,
  edges := [(0, 6), (0, 7), (1, 6), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (6, 8), (7, 8), (7, 9)],
  weights := [25, 25, 25, 25, 49, 49, 49, 25, 49, 25],
  dualCuts := [(413, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1010_valid : lpqSparseCertificateCheck lpqOrder10Cert1010 = true := by
  decide +kernel

def lpqOrder10Cert1011 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2941,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (2, 3), (2, 4), (2, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1011_valid : lpqSparseCertificateCheck lpqOrder10Cert1011 = true := by
  decide +kernel

def lpqOrder10Cert1012 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2942,
  edges := [(0, 6), (0, 7), (1, 6), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1012_valid : lpqSparseCertificateCheck lpqOrder10Cert1012 = true := by
  decide +kernel

def lpqOrder10Cert1013 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2943,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 8), (7, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1013_valid : lpqSparseCertificateCheck lpqOrder10Cert1013 = true := by
  decide +kernel

def lpqOrder10Cert1014 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2946,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  demands := [(0, 8), (1, 2), (1, 8), (2, 8), (2, 9), (3, 7), (4, 7), (5, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(1, ((1 : ℚ) / (2 : ℚ))), (2, ((24 : ℚ) / (1 : ℚ))), (412, ((49 : ℚ) / (2 : ℚ))), (445, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1014_valid : lpqSparseCertificateCheck lpqOrder10Cert1014 = true := by
  decide +kernel

def lpqOrder10Cert1015 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2948,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9), (6, 8)],
  demands := [(1, 8), (2, 5), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(140, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1015_valid : lpqSparseCertificateCheck lpqOrder10Cert1015 = true := by
  decide +kernel

def lpqOrder10Cert1016 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2949,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9), (7, 9)],
  demands := [(0, 8), (1, 2), (1, 8), (2, 8), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (4 : ℚ))), (17, ((25 : ℚ) / (4 : ℚ))), (144, ((25 : ℚ) / (2 : ℚ))), (445, ((25 : ℚ) / (4 : ℚ))), (478, ((25 : ℚ) / (4 : ℚ)))],
  dualUpper := [],
  recordedValue := ((275 : ℚ) / (4 : ℚ))
}
theorem lpqOrder10Cert1016_valid : lpqSparseCertificateCheck lpqOrder10Cert1016 = true := by
  decide +kernel

def lpqOrder10Cert1017 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2950,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9), (7, 9)],
  demands := [(0, 8), (1, 2), (1, 8), (2, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (412, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1017_valid : lpqSparseCertificateCheck lpqOrder10Cert1017 = true := by
  decide +kernel

def lpqOrder10Cert1018 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2951,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1018_valid : lpqSparseCertificateCheck lpqOrder10Cert1018 = true := by
  decide +kernel

def lpqOrder10Cert1019 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2952,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1019_valid : lpqSparseCertificateCheck lpqOrder10Cert1019 = true := by
  decide +kernel

def lpqOrder10Cert1020 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2953,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1020_valid : lpqSparseCertificateCheck lpqOrder10Cert1020 = true := by
  decide +kernel

def lpqOrder10Cert1021 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2954,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (2, 3), (2, 4), (2, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1021_valid : lpqSparseCertificateCheck lpqOrder10Cert1021 = true := by
  decide +kernel

def lpqOrder10Cert1022 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2955,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1022_valid : lpqSparseCertificateCheck lpqOrder10Cert1022 = true := by
  decide +kernel

def lpqOrder10Cert1023 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2956,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1023_valid : lpqSparseCertificateCheck lpqOrder10Cert1023 = true := by
  decide +kernel

def lpqOrder10Cert1024 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2957,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1024_valid : lpqSparseCertificateCheck lpqOrder10Cert1024 = true := by
  decide +kernel

def lpqOrder10Cert1025 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2963,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (2, 4), (2, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1025_valid : lpqSparseCertificateCheck lpqOrder10Cert1025 = true := by
  decide +kernel

def lpqOrder10Cert1026 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2964,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (2, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(413, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1026_valid : lpqSparseCertificateCheck lpqOrder10Cert1026 = true := by
  decide +kernel

def lpqOrder10Cert1027 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2965,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (2, 5), (7, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1027_valid : lpqSparseCertificateCheck lpqOrder10Cert1027 = true := by
  decide +kernel

def lpqOrder10Cert1028 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2966,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (7, 8), (7, 9)],
  weights := [25, 25, 25, 25, 49, 49, 49, 25, 25],
  dualCuts := [(413, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1028_valid : lpqSparseCertificateCheck lpqOrder10Cert1028 = true := by
  decide +kernel

def lpqOrder10Cert1029 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2967,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (2, 3), (2, 4), (2, 5), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1029_valid : lpqSparseCertificateCheck lpqOrder10Cert1029 = true := by
  decide +kernel

def lpqOrder10Cert1030 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2968,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 2), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(413, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1030_valid : lpqSparseCertificateCheck lpqOrder10Cert1030 = true := by
  decide +kernel

def lpqOrder10Cert1031 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2969,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (7, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1031_valid : lpqSparseCertificateCheck lpqOrder10Cert1031 = true := by
  decide +kernel

end Erdos23
