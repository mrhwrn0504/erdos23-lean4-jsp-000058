module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0552 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1686,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (6, 8), (8, 9)],
  weights := [25, 25, 25, 25, 49, 49, 49, 49, 25, 25],
  dualCuts := [(135, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0552_valid : lpqSparseCertificateCheck lpqOrder10Cert0552 = true := by
  decide +kernel

def lpqOrder10Cert0553 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1689,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (8, 9)],
  demands := [(0, 7), (1, 6), (2, 6), (3, 6), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0553_valid : lpqSparseCertificateCheck lpqOrder10Cert0553 = true := by
  decide +kernel

def lpqOrder10Cert0554 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1691,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(0, 2), (2, 3), (2, 9), (4, 7), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0554_valid : lpqSparseCertificateCheck lpqOrder10Cert0554 = true := by
  decide +kernel

def lpqOrder10Cert0555 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1692,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  demands := [(4, 7), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0555_valid : lpqSparseCertificateCheck lpqOrder10Cert0555 = true := by
  decide +kernel

def lpqOrder10Cert0556 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1701,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 4), (0, 5), (1, 4), (1, 5), (2, 3), (3, 4), (3, 5), (6, 7), (6, 9), (8, 9)],
  weights := [25, 49, 49, 25, 25, 25, 49, 49, 25, 49, 25],
  dualCuts := [(346, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0556_valid : lpqSparseCertificateCheck lpqOrder10Cert0556 = true := by
  decide +kernel

def lpqOrder10Cert0557 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1702,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0557_valid : lpqSparseCertificateCheck lpqOrder10Cert0557 = true := by
  decide +kernel

def lpqOrder10Cert0558 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1703,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 1), (0, 2), (0, 5), (1, 4), (2, 3), (2, 4), (2, 5), (4, 5), (6, 7), (6, 9), (7, 8)],
  weights := [25, 49, 25, 25, 25, 49, 25, 25, 49, 25, 25],
  dualCuts := [(66, ((24 : ℚ) / (1 : ℚ))), (339, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0558_valid : lpqSparseCertificateCheck lpqOrder10Cert0558 = true := by
  decide +kernel

def lpqOrder10Cert0559 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1704,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 2), (0, 4), (2, 3), (2, 4), (2, 5), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (4 : ℚ))), (8, ((25 : ℚ) / (4 : ℚ))), (203, ((25 : ℚ) / (2 : ℚ))), (471, ((25 : ℚ) / (4 : ℚ))), (477, ((25 : ℚ) / (4 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0559_valid : lpqSparseCertificateCheck lpqOrder10Cert0559 = true := by
  decide +kernel

def lpqOrder10Cert0560 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1706,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 1), (0, 4), (1, 5), (2, 4), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(201, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0560_valid : lpqSparseCertificateCheck lpqOrder10Cert0560 = true := by
  decide +kernel

def lpqOrder10Cert0561 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1708,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 4), (2, 4), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(40, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0561_valid : lpqSparseCertificateCheck lpqOrder10Cert0561 = true := by
  decide +kernel

def lpqOrder10Cert0562 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1709,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 1), (0, 2), (1, 5), (2, 3), (2, 4), (2, 5), (6, 7), (6, 8), (7, 9)],
  weights := [25, 49, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(67, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [(7, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0562_valid : lpqSparseCertificateCheck lpqOrder10Cert0562 = true := by
  decide +kernel

def lpqOrder10Cert0563 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1711,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (2, 3), (2, 4), (2, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0563_valid : lpqSparseCertificateCheck lpqOrder10Cert0563 = true := by
  decide +kernel

def lpqOrder10Cert0564 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1713,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 1), (1, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0564_valid : lpqSparseCertificateCheck lpqOrder10Cert0564 = true := by
  decide +kernel

def lpqOrder10Cert0565 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1715,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0565_valid : lpqSparseCertificateCheck lpqOrder10Cert0565 = true := by
  decide +kernel

def lpqOrder10Cert0566 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1718,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (3, 5), (4, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((1 : ℚ) / (2 : ℚ))), (142, ((49 : ℚ) / (2 : ℚ))), (414, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0566_valid : lpqSparseCertificateCheck lpqOrder10Cert0566 = true := by
  decide +kernel

def lpqOrder10Cert0567 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1724,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0567_valid : lpqSparseCertificateCheck lpqOrder10Cert0567 = true := by
  decide +kernel

def lpqOrder10Cert0568 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1729,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0568_valid : lpqSparseCertificateCheck lpqOrder10Cert0568 = true := by
  decide +kernel

def lpqOrder10Cert0569 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1730,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(0, 2), (2, 3), (2, 4), (2, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0569_valid : lpqSparseCertificateCheck lpqOrder10Cert0569 = true := by
  decide +kernel

def lpqOrder10Cert0570 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1731,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(1, 5), (2, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (67, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0570_valid : lpqSparseCertificateCheck lpqOrder10Cert0570 = true := by
  decide +kernel

def lpqOrder10Cert0571 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1732,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  demands := [(2, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0571_valid : lpqSparseCertificateCheck lpqOrder10Cert0571 = true := by
  decide +kernel

def lpqOrder10Cert0572 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1733,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (2, 3), (2, 4), (2, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0572_valid : lpqSparseCertificateCheck lpqOrder10Cert0572 = true := by
  decide +kernel

def lpqOrder10Cert0573 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1734,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0573_valid : lpqSparseCertificateCheck lpqOrder10Cert0573 = true := by
  decide +kernel

def lpqOrder10Cert0574 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1735,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0574_valid : lpqSparseCertificateCheck lpqOrder10Cert0574 = true := by
  decide +kernel

def lpqOrder10Cert0575 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1736,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0575_valid : lpqSparseCertificateCheck lpqOrder10Cert0575 = true := by
  decide +kernel

end Erdos23
