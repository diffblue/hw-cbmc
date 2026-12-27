-- IEEE 1076-2008 16.2.2: the attributes 'pos, 'val, 'succ, 'pred,
-- 'leftof and 'rightof of discrete types
entity enumeration_attributes1 is
  port(y : out integer range 0 to 3);
end;
architecture rtl of enumeration_attributes1 is
  type color is (red, green, blue, yellow);
begin
  y <= color'pos(blue);
  p1: assert color'pos(green) = 1;
  p2: assert color'val(3) = yellow;
  p3: assert color'succ(red) = green and color'pred(blue) = green;
  p4: assert color'leftof(green) = red and color'rightof(green) = blue;
  p5: assert integer'succ(4) = 5;
  p6: assert y = 2;
end;
