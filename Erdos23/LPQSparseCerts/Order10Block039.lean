module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0936 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2783,
  edges := [(0, 6), (0, 7), (1, 6), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9), (6, 8), (7, 8), (8, 9)],
  demands := [(0, 5), (1, 2), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(273, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0936_valid : lpqSparseCertificateCheck lpqOrder10Cert0936 = true := by
  decide +kernel

def lpqOrder10Cert0937 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2791,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(134, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0937_valid : lpqSparseCertificateCheck lpqOrder10Cert0937 = true := by
  decide +kernel

def lpqOrder10Cert0938 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2792,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (24, ((25 : ℚ) / (2 : ℚ))), (415, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0938_valid : lpqSparseCertificateCheck lpqOrder10Cert0938 = true := by
  decide +kernel

def lpqOrder10Cert0939 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2793,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0939_valid : lpqSparseCertificateCheck lpqOrder10Cert0939 = true := by
  decide +kernel

def lpqOrder10Cert0940 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2794,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0940_valid : lpqSparseCertificateCheck lpqOrder10Cert0940 = true := by
  decide +kernel

def lpqOrder10Cert0941 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2795,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (2, 4), (2, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0941_valid : lpqSparseCertificateCheck lpqOrder10Cert0941 = true := by
  decide +kernel

def lpqOrder10Cert0942 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2796,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(2, 4), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0942_valid : lpqSparseCertificateCheck lpqOrder10Cert0942 = true := by
  decide +kernel

def lpqOrder10Cert0943 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2797,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5)],
  weights := [25, 25, 25],
  dualCuts := [(511, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0943_valid : lpqSparseCertificateCheck lpqOrder10Cert0943 = true := by
  decide +kernel

def lpqOrder10Cert0944 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2798,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0944_valid : lpqSparseCertificateCheck lpqOrder10Cert0944 = true := by
  decide +kernel

def lpqOrder10Cert0945 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2806,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  demands := [(0, 3), (3, 9), (4, 8), (5, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(132, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0945_valid : lpqSparseCertificateCheck lpqOrder10Cert0945 = true := by
  decide +kernel

def lpqOrder10Cert0946 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2808,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0946_valid : lpqSparseCertificateCheck lpqOrder10Cert0946 = true := by
  decide +kernel

def lpqOrder10Cert0947 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2811,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0947_valid : lpqSparseCertificateCheck lpqOrder10Cert0947 = true := by
  decide +kernel

def lpqOrder10Cert0948 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2812,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0948_valid : lpqSparseCertificateCheck lpqOrder10Cert0948 = true := by
  decide +kernel

def lpqOrder10Cert0949 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2813,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(2, 4), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0949_valid : lpqSparseCertificateCheck lpqOrder10Cert0949 = true := by
  decide +kernel

def lpqOrder10Cert0950 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2814,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0950_valid : lpqSparseCertificateCheck lpqOrder10Cert0950 = true := by
  decide +kernel

def lpqOrder10Cert0951 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2815,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0951_valid : lpqSparseCertificateCheck lpqOrder10Cert0951 = true := by
  decide +kernel

def lpqOrder10Cert0952 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2828,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (2, 3), (2, 4), (2, 5), (4, 5), (6, 9), (7, 8), (7, 9)],
  weights := [25, 25, 49, 25, 25, 49, 49, 81, 25, 25, 25, 49],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (16, ((7 : ℚ) / (1 : ℚ))), (272, ((18 : ℚ) / (1 : ℚ))), (412, ((31 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((81 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0952_valid : lpqSparseCertificateCheck lpqOrder10Cert0952 = true := by
  decide +kernel

def lpqOrder10Cert0953 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2829,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 2), (1, 5), (2, 3), (2, 4), (2, 5), (4, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(66, ((49 : ℚ) / (2 : ℚ))), (272, ((49 : ℚ) / (2 : ℚ))), (274, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0953_valid : lpqSparseCertificateCheck lpqOrder10Cert0953 = true := by
  decide +kernel

def lpqOrder10Cert0954 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2830,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 5), (2, 5), (4, 5), (6, 9), (7, 9)],
  weights := [25, 25, 49, 25, 25, 25, 25, 25],
  dualCuts := [(276, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ))), (2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0954_valid : lpqSparseCertificateCheck lpqOrder10Cert0954 = true := by
  decide +kernel

def lpqOrder10Cert0955 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2831,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 5), (2, 5), (4, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0955_valid : lpqSparseCertificateCheck lpqOrder10Cert0955 = true := by
  decide +kernel

def lpqOrder10Cert0956 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2833,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (66, ((25 : ℚ) / (2 : ℚ))), (412, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0956_valid : lpqSparseCertificateCheck lpqOrder10Cert0956 = true := by
  decide +kernel

def lpqOrder10Cert0957 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2834,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (6, 9), (7, 8), (7, 9)],
  weights := [25, 25, 25, 25, 49, 49, 49, 25, 25, 49],
  dualCuts := [(413, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0957_valid : lpqSparseCertificateCheck lpqOrder10Cert0957 = true := by
  decide +kernel

def lpqOrder10Cert0958 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2835,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 2), (2, 3), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0958_valid : lpqSparseCertificateCheck lpqOrder10Cert0958 = true := by
  decide +kernel

def lpqOrder10Cert0959 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2836,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(0, 3), (0, 4), (0, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0959_valid : lpqSparseCertificateCheck lpqOrder10Cert0959 = true := by
  decide +kernel

end Erdos23
