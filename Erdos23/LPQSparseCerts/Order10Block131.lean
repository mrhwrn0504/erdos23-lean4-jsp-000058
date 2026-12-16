module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert3144 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9343,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3144_valid : lpqSparseCertificateCheck lpqOrder10Cert3144 = true := by
  decide +kernel

def lpqOrder10Cert3145 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9346,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3145_valid : lpqSparseCertificateCheck lpqOrder10Cert3145 = true := by
  decide +kernel

def lpqOrder10Cert3146 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9347,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3146_valid : lpqSparseCertificateCheck lpqOrder10Cert3146 = true := by
  decide +kernel

def lpqOrder10Cert3147 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9349,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3147_valid : lpqSparseCertificateCheck lpqOrder10Cert3147 = true := by
  decide +kernel

def lpqOrder10Cert3148 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9356,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9)],
  demands := [(1, 3), (1, 4), (2, 3), (2, 4), (5, 6), (5, 7), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(16, ((1 : ℚ) / (2 : ℚ))), (163, ((49 : ℚ) / (2 : ℚ))), (332, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3148_valid : lpqSparseCertificateCheck lpqOrder10Cert3148 = true := by
  decide +kernel

def lpqOrder10Cert3149 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9357,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 3), (1, 3), (3, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(198, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3149_valid : lpqSparseCertificateCheck lpqOrder10Cert3149 = true := by
  decide +kernel

def lpqOrder10Cert3150 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9358,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3150_valid : lpqSparseCertificateCheck lpqOrder10Cert3150 = true := by
  decide +kernel

def lpqOrder10Cert3151 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9360,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3151_valid : lpqSparseCertificateCheck lpqOrder10Cert3151 = true := by
  decide +kernel

def lpqOrder10Cert3152 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9361,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(1, 4), (2, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3152_valid : lpqSparseCertificateCheck lpqOrder10Cert3152 = true := by
  decide +kernel

def lpqOrder10Cert3153 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9368,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3153_valid : lpqSparseCertificateCheck lpqOrder10Cert3153 = true := by
  decide +kernel

def lpqOrder10Cert3154 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9371,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 3), (0, 4), (1, 3), (1, 4), (5, 6), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (334, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3154_valid : lpqSparseCertificateCheck lpqOrder10Cert3154 = true := by
  decide +kernel

def lpqOrder10Cert3155 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9372,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (5, 7), (5, 8), (5, 9), (6, 8), (6, 9)],
  weights := [25, 49, 49, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(462, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3155_valid : lpqSparseCertificateCheck lpqOrder10Cert3155 = true := by
  decide +kernel

def lpqOrder10Cert3156 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9373,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 3), (0, 4), (2, 3), (2, 4), (5, 6), (5, 7), (5, 9), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(332, ((25 : ℚ) / (1 : ℚ))), (495, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3156_valid : lpqSparseCertificateCheck lpqOrder10Cert3156 = true := by
  decide +kernel

def lpqOrder10Cert3157 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9374,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  demands := [(0, 4), (1, 4), (3, 4), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(330, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3157_valid : lpqSparseCertificateCheck lpqOrder10Cert3157 = true := by
  decide +kernel

def lpqOrder10Cert3158 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9376,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9)],
  demands := [(1, 3), (1, 4), (2, 3), (2, 4), (5, 7), (6, 7), (7, 8), (8, 9)],
  weights := [25, 25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(332, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3158_valid : lpqSparseCertificateCheck lpqOrder10Cert3158 = true := by
  decide +kernel

def lpqOrder10Cert3159 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9377,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (1, 3), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(324, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3159_valid : lpqSparseCertificateCheck lpqOrder10Cert3159 = true := by
  decide +kernel

def lpqOrder10Cert3160 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9379,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3160_valid : lpqSparseCertificateCheck lpqOrder10Cert3160 = true := by
  decide +kernel

def lpqOrder10Cert3161 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9380,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  demands := [(5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3161_valid : lpqSparseCertificateCheck lpqOrder10Cert3161 = true := by
  decide +kernel

def lpqOrder10Cert3162 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9381,
  edges := [(0, 6), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (3, 5), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((1 : ℚ) / (2 : ℚ))), (206, ((49 : ℚ) / (2 : ℚ))), (478, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3162_valid : lpqSparseCertificateCheck lpqOrder10Cert3162 = true := by
  decide +kernel

def lpqOrder10Cert3163 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9384,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 7), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (4, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(350, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3163_valid : lpqSparseCertificateCheck lpqOrder10Cert3163 = true := by
  decide +kernel

def lpqOrder10Cert3164 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9385,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (4, 9), (7, 8), (8, 9)],
  demands := [(2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (70, ((25 : ℚ) / (2 : ℚ))), (334, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3164_valid : lpqSparseCertificateCheck lpqOrder10Cert3164 = true := by
  decide +kernel

def lpqOrder10Cert3165 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9386,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(2, 3), (2, 4), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3165_valid : lpqSparseCertificateCheck lpqOrder10Cert3165 = true := by
  decide +kernel

def lpqOrder10Cert3166 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9387,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (0, 4), (5, 6), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3166_valid : lpqSparseCertificateCheck lpqOrder10Cert3166 = true := by
  decide +kernel

def lpqOrder10Cert3167 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9388,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3167_valid : lpqSparseCertificateCheck lpqOrder10Cert3167 = true := by
  decide +kernel

end Erdos23
