module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3168 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9389,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3168_valid : lpqSparseCertificateCheck lpqOrder10Cert3168 = true := by
  decide +kernel

def lpqOrder10Cert3169 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9395,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 3), (0, 4), (1, 3), (1, 4), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(334, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3169_valid : lpqSparseCertificateCheck lpqOrder10Cert3169 = true := by
  decide +kernel

def lpqOrder10Cert3170 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9396,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 1), (0, 2), (1, 4), (2, 4), (5, 6), (5, 8), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(163, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3170_valid : lpqSparseCertificateCheck lpqOrder10Cert3170 = true := by
  decide +kernel

def lpqOrder10Cert3171 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9397,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 4), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(334, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3171_valid : lpqSparseCertificateCheck lpqOrder10Cert3171 = true := by
  decide +kernel

def lpqOrder10Cert3172 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9398,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8)],
  demands := [(0, 6), (1, 7), (1, 9), (2, 7), (2, 9), (3, 6), (3, 8), (4, 6), (4, 8)],
  weights := [25, 25, 25, 25, 25, 49, 25, 49, 25],
  dualCuts := [(163, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3172_valid : lpqSparseCertificateCheck lpqOrder10Cert3172 = true := by
  decide +kernel

def lpqOrder10Cert3173 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9399,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (1, 3), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(326, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3173_valid : lpqSparseCertificateCheck lpqOrder10Cert3173 = true := by
  decide +kernel

def lpqOrder10Cert3174 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9401,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3174_valid : lpqSparseCertificateCheck lpqOrder10Cert3174 = true := by
  decide +kernel

def lpqOrder10Cert3175 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9402,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3175_valid : lpqSparseCertificateCheck lpqOrder10Cert3175 = true := by
  decide +kernel

def lpqOrder10Cert3176 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9403,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 7)],
  demands := [(0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 49, 25, 25, 49, 25, 25],
  dualCuts := [(348, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3176_valid : lpqSparseCertificateCheck lpqOrder10Cert3176 = true := by
  decide +kernel

def lpqOrder10Cert3177 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9406,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3177_valid : lpqSparseCertificateCheck lpqOrder10Cert3177 = true := by
  decide +kernel

def lpqOrder10Cert3178 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9407,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3178_valid : lpqSparseCertificateCheck lpqOrder10Cert3178 = true := by
  decide +kernel

def lpqOrder10Cert3179 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9411,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3179_valid : lpqSparseCertificateCheck lpqOrder10Cert3179 = true := by
  decide +kernel

def lpqOrder10Cert3180 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9417,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3180_valid : lpqSparseCertificateCheck lpqOrder10Cert3180 = true := by
  decide +kernel

def lpqOrder10Cert3181 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9420,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3181_valid : lpqSparseCertificateCheck lpqOrder10Cert3181 = true := by
  decide +kernel

def lpqOrder10Cert3182 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9421,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3182_valid : lpqSparseCertificateCheck lpqOrder10Cert3182 = true := by
  decide +kernel

def lpqOrder10Cert3183 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9422,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3183_valid : lpqSparseCertificateCheck lpqOrder10Cert3183 = true := by
  decide +kernel

def lpqOrder10Cert3184 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9424,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3184_valid : lpqSparseCertificateCheck lpqOrder10Cert3184 = true := by
  decide +kernel

def lpqOrder10Cert3185 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9426,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3185_valid : lpqSparseCertificateCheck lpqOrder10Cert3185 = true := by
  decide +kernel

def lpqOrder10Cert3186 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9433,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3186_valid : lpqSparseCertificateCheck lpqOrder10Cert3186 = true := by
  decide +kernel

def lpqOrder10Cert3187 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9434,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3187_valid : lpqSparseCertificateCheck lpqOrder10Cert3187 = true := by
  decide +kernel

def lpqOrder10Cert3188 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9435,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 9), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3188_valid : lpqSparseCertificateCheck lpqOrder10Cert3188 = true := by
  decide +kernel

def lpqOrder10Cert3189 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9439,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 3), (0, 4), (1, 3), (1, 4), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(334, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3189_valid : lpqSparseCertificateCheck lpqOrder10Cert3189 = true := by
  decide +kernel

def lpqOrder10Cert3190 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9440,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 4), (1, 4), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(334, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3190_valid : lpqSparseCertificateCheck lpqOrder10Cert3190 = true := by
  decide +kernel

def lpqOrder10Cert3191 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9442,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3191_valid : lpqSparseCertificateCheck lpqOrder10Cert3191 = true := by
  decide +kernel

end Erdos23
