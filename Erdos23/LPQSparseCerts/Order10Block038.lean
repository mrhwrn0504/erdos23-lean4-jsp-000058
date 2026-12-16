module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0912 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2715,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0912_valid : lpqSparseCertificateCheck lpqOrder10Cert0912 = true := by
  decide +kernel

def lpqOrder10Cert0913 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2716,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 8), (7, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0913_valid : lpqSparseCertificateCheck lpqOrder10Cert0913 = true := by
  decide +kernel

def lpqOrder10Cert0914 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2717,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0914_valid : lpqSparseCertificateCheck lpqOrder10Cert0914 = true := by
  decide +kernel

def lpqOrder10Cert0915 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2718,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0915_valid : lpqSparseCertificateCheck lpqOrder10Cert0915 = true := by
  decide +kernel

def lpqOrder10Cert0916 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2719,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0916_valid : lpqSparseCertificateCheck lpqOrder10Cert0916 = true := by
  decide +kernel

def lpqOrder10Cert0917 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2720,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0917_valid : lpqSparseCertificateCheck lpqOrder10Cert0917 = true := by
  decide +kernel

def lpqOrder10Cert0918 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2724,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0918_valid : lpqSparseCertificateCheck lpqOrder10Cert0918 = true := by
  decide +kernel

def lpqOrder10Cert0919 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2732,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (8, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0919_valid : lpqSparseCertificateCheck lpqOrder10Cert0919 = true := by
  decide +kernel

def lpqOrder10Cert0920 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2733,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0920_valid : lpqSparseCertificateCheck lpqOrder10Cert0920 = true := by
  decide +kernel

def lpqOrder10Cert0921 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2734,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0921_valid : lpqSparseCertificateCheck lpqOrder10Cert0921 = true := by
  decide +kernel

def lpqOrder10Cert0922 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2740,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (2, 3), (2, 4), (2, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0922_valid : lpqSparseCertificateCheck lpqOrder10Cert0922 = true := by
  decide +kernel

def lpqOrder10Cert0923 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2741,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0923_valid : lpqSparseCertificateCheck lpqOrder10Cert0923 = true := by
  decide +kernel

def lpqOrder10Cert0924 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2742,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5)],
  weights := [25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0924_valid : lpqSparseCertificateCheck lpqOrder10Cert0924 = true := by
  decide +kernel

def lpqOrder10Cert0925 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2743,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0925_valid : lpqSparseCertificateCheck lpqOrder10Cert0925 = true := by
  decide +kernel

def lpqOrder10Cert0926 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2755,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (3, 5), (4, 5), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(66, ((49 : ℚ) / (2 : ℚ))), (82, ((1 : ℚ) / (2 : ℚ))), (272, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0926_valid : lpqSparseCertificateCheck lpqOrder10Cert0926 = true := by
  decide +kernel

def lpqOrder10Cert0927 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2756,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5), (6, 9), (7, 8), (8, 9)],
  weights := [25, 25, 25, 25, 49, 49, 49, 81, 81, 25, 25, 49],
  dualCuts := [(173, ((56 : ℚ) / (1 : ℚ))), (338, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((81 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0927_valid : lpqSparseCertificateCheck lpqOrder10Cert0927 = true := by
  decide +kernel

def lpqOrder10Cert0928 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2757,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 2), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5), (6, 9), (8, 9)],
  weights := [25, 25, 49, 25, 25, 49, 49, 25, 25],
  dualCuts := [(274, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0928_valid : lpqSparseCertificateCheck lpqOrder10Cert0928 = true := by
  decide +kernel

def lpqOrder10Cert0929 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2758,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (2, 5), (3, 5), (4, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (206, ((25 : ℚ) / (2 : ℚ))), (415, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0929_valid : lpqSparseCertificateCheck lpqOrder10Cert0929 = true := by
  decide +kernel

def lpqOrder10Cert0930 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2759,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 5), (2, 5), (3, 5), (4, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0930_valid : lpqSparseCertificateCheck lpqOrder10Cert0930 = true := by
  decide +kernel

def lpqOrder10Cert0931 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2760,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 2), (2, 4), (2, 5), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(189, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0931_valid : lpqSparseCertificateCheck lpqOrder10Cert0931 = true := by
  decide +kernel

def lpqOrder10Cert0932 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2761,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(1, 2), (2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(322, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0932_valid : lpqSparseCertificateCheck lpqOrder10Cert0932 = true := by
  decide +kernel

def lpqOrder10Cert0933 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2762,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(7, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0933_valid : lpqSparseCertificateCheck lpqOrder10Cert0933 = true := by
  decide +kernel

def lpqOrder10Cert0934 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2777,
  edges := [(0, 6), (0, 7), (1, 6), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9), (6, 8), (7, 8)],
  demands := [(0, 5), (1, 2), (2, 5), (3, 9), (4, 9), (5, 8), (7, 9)],
  weights := [25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(273, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0934_valid : lpqSparseCertificateCheck lpqOrder10Cert0934 = true := by
  decide +kernel

def lpqOrder10Cert0935 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2780,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9), (6, 8), (6, 9)],
  demands := [(0, 7), (1, 7), (2, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(202, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0935_valid : lpqSparseCertificateCheck lpqOrder10Cert0935 = true := by
  decide +kernel

end Erdos23
