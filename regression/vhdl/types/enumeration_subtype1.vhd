-- IEEE 1076-2008 5.2.1: a range constraint applies to any scalar type,
-- including enumeration types such as character and user-defined ones
entity enumeration_subtype1 is
  port(y : out boolean);
end;
architecture rtl of enumeration_subtype1 is
  subtype lowercase is character range 'a' to 'z';
  type color is (red, green, blue, yellow);
  subtype warm is color range red to green;
  constant c : lowercase := 'q';
  constant w : warm := green;
begin
  y <= w = green;
  p1: assert lowercase'left = 'a' and lowercase'right = 'z';
  p2: assert warm'high = green;
  p3: assert c = 'q' and y;
end;
