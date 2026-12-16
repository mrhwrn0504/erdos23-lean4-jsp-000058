module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0720 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2233,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(0, 3), (0, 4), (0, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0720_valid : lpqSparseCertificateCheck lpqOrder10Cert0720 = true := by
  decide +kernel

def lpqOrder10Cert0721 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2234,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0721_valid : lpqSparseCertificateCheck lpqOrder10Cert0721 = true := by
  decide +kernel

def lpqOrder10Cert0722 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2240,
  edges := [(0, 6), (0, 7), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9), (6, 8)],
  demands := [(0, 5), (1, 8), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (6, 9)],
  weights := [25, 25, 25, 25, 49, 25, 49, 49, 25],
  dualCuts := [(339, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0722_valid : lpqSparseCertificateCheck lpqOrder10Cert0722 = true := by
  decide +kernel

def lpqOrder10Cert0723 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2247,
  edges := [(0, 6), (0, 8), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (7, 8), (7, 9)],
  demands := [(0, 5), (1, 6), (2, 6), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0723_valid : lpqSparseCertificateCheck lpqOrder10Cert0723 = true := by
  decide +kernel

def lpqOrder10Cert0724 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2249,
  edges := [(0, 6), (0, 7), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 8), (7, 8), (7, 9)],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0724_valid : lpqSparseCertificateCheck lpqOrder10Cert0724 = true := by
  decide +kernel

def lpqOrder10Cert0725 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2256,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 3), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0725_valid : lpqSparseCertificateCheck lpqOrder10Cert0725 = true := by
  decide +kernel

def lpqOrder10Cert0726 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2258,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (3, 4), (3, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0726_valid : lpqSparseCertificateCheck lpqOrder10Cert0726 = true := by
  decide +kernel

def lpqOrder10Cert0727 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2260,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0727_valid : lpqSparseCertificateCheck lpqOrder10Cert0727 = true := by
  decide +kernel

def lpqOrder10Cert0728 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2263,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (7, 9), (8, 9)],
  demands := [(1, 6), (2, 6), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0728_valid : lpqSparseCertificateCheck lpqOrder10Cert0728 = true := by
  decide +kernel

def lpqOrder10Cert0729 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2266,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0729_valid : lpqSparseCertificateCheck lpqOrder10Cert0729 = true := by
  decide +kernel

def lpqOrder10Cert0730 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2267,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0730_valid : lpqSparseCertificateCheck lpqOrder10Cert0730 = true := by
  decide +kernel

def lpqOrder10Cert0731 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2268,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0731_valid : lpqSparseCertificateCheck lpqOrder10Cert0731 = true := by
  decide +kernel

def lpqOrder10Cert0732 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2274,
  edges := [(0, 6), (0, 7), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 9)],
  demands := [(1, 8), (2, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0732_valid : lpqSparseCertificateCheck lpqOrder10Cert0732 = true := by
  decide +kernel

def lpqOrder10Cert0733 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2280,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (2, 3), (2, 4), (2, 5), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (276, ((25 : ℚ) / (2 : ℚ))), (413, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0733_valid : lpqSparseCertificateCheck lpqOrder10Cert0733 = true := by
  decide +kernel

def lpqOrder10Cert0734 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2281,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(1, 5), (2, 3), (2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0734_valid : lpqSparseCertificateCheck lpqOrder10Cert0734 = true := by
  decide +kernel

def lpqOrder10Cert0735 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2282,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(0, 3), (0, 4), (0, 5), (2, 3), (2, 4), (2, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(413, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0735_valid : lpqSparseCertificateCheck lpqOrder10Cert0735 = true := by
  decide +kernel

def lpqOrder10Cert0736 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2283,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(2, 3), (2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0736_valid : lpqSparseCertificateCheck lpqOrder10Cert0736 = true := by
  decide +kernel

def lpqOrder10Cert0737 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2284,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (2, 4), (2, 5), (3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0737_valid : lpqSparseCertificateCheck lpqOrder10Cert0737 = true := by
  decide +kernel

def lpqOrder10Cert0738 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2285,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (1, 5), (2, 4), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(274, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0738_valid : lpqSparseCertificateCheck lpqOrder10Cert0738 = true := by
  decide +kernel

def lpqOrder10Cert0739 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2286,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (0, 5), (2, 5), (4, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (463, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0739_valid : lpqSparseCertificateCheck lpqOrder10Cert0739 = true := by
  decide +kernel

def lpqOrder10Cert0740 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2287,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 5), (2, 5), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0740_valid : lpqSparseCertificateCheck lpqOrder10Cert0740 = true := by
  decide +kernel

def lpqOrder10Cert0741 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2288,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(0, 3), (0, 4), (0, 5), (2, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0741_valid : lpqSparseCertificateCheck lpqOrder10Cert0741 = true := by
  decide +kernel

def lpqOrder10Cert0742 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2289,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(2, 5), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0742_valid : lpqSparseCertificateCheck lpqOrder10Cert0742 = true := by
  decide +kernel

def lpqOrder10Cert0743 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2290,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  demands := [(0, 3), (0, 4), (0, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0743_valid : lpqSparseCertificateCheck lpqOrder10Cert0743 = true := by
  decide +kernel

end Erdos23
