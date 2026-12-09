-- IEEE 1076-2008 5.2.1: a range constraint applies to any scalar type,
-- including enumeration types with character literals and user-defined
-- ones; T'left is the left bound of the subtype (16.2.2)
entity enumeration_subtype1 is
  port(y : out boolean);
end;
architecture rtl of enumeration_subtype1 is
  type letter is ('a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'j', 'k',
                  'l', 'm', 'n', 'o', 'p', 'q', 'r', 's', 't', 'u', 'v',
                  'w', 'x', 'y', 'z', 'A', 'B', 'C', 'D', 'E', 'F');
  subtype lowercase is letter range 'a' to 'z';
  subtype reversed is letter range 'z' downto 'a';
  type color is (red, green, blue, yellow);
  subtype warm is color range red to green;
  subtype cool is color range color'low to green;
  constant c : lowercase := 'q';
  constant w : warm := green;
  signal s : warm;
begin
  y <= w = green;
  p1: assert lowercase'left = 'a' and lowercase'right = 'z';
  p2: assert warm'high = green and warm'low = red and warm'right = green;
  p3: assert c = 'q' and y;
  p4: assert reversed'left = 'z' and reversed'low = 'a';
  p5: assert cool'high = green;
  p6: assert s = red;
end;
