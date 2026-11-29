-- IEEE 1076-2008 16.2.2: the attributes 'pos, 'val, 'succ, 'pred,
-- 'leftof and 'rightof of discrete types
entity enumeration_attributes1 is
  port(y : out integer range 0 to 3;
       s : in integer range 0 to 2);
end;
architecture rtl of enumeration_attributes1 is
  type color is (red, green, blue, yellow);
  -- 'leftof and 'rightof follow the direction of the range of the subtype
  subtype countdown is integer range 7 downto 0;
  signal c : color := green;
begin
  y <= color'pos(blue);
  p1: assert color'pos(green) = 1;
  p2: assert color'val(3) = yellow;
  p3: assert color'succ(red) = green and color'pred(blue) = green;
  p4: assert color'leftof(green) = red and color'rightof(green) = blue;
  p5: assert integer'succ(4) = 5;
  p6: assert y = 2;
  -- the position number of an integer is the integer
  p7: assert integer'pos(5) = 5 and integer'val(7) = 7;
  -- in a descending range, the left of a value is its successor
  p8: assert countdown'leftof(3) = 4 and countdown'rightof(3) = 2;
  -- 'pos and 'val on an integer subtype yield the base type
  p9: assert countdown'pos(7) = 7 and countdown'val(9) = 9;
  -- the predefined enumeration types
  p10: assert boolean'pos(true) = 1 and bit'val(0) = '0';
  p11: assert bit'pos('1') = 1 and std_logic'pos('1') = 3;
  -- non-static arguments: a signal
  p12: assert color'pos(c) = 1 and color'val(color'pos(c)) = c;
  p13: assert color'succ(c) = blue and color'pred(c) = red;
  p14: assert integer'pos(s) = s and countdown'leftof(s) = s + 1;
  p15: assert boolean'val(s) = (s = 1);
end;
