-- IEEE 1076-2008 16.3: type character has the 256 characters of
-- ISO 8859-1 in the order of their codes; the non-graphic characters
-- are identifiers such as NUL, CR, LF and DEL
entity character_names1 is
  port(y : out boolean);
end;
architecture rtl of character_names1 is
  constant terminator : character := NUL;
  constant newline : string := CR & LF;
  constant greeting : string := "Hello" & NUL;
begin
  y <= terminator = NUL;
  p1: assert character'left = NUL and character'low = NUL;
  p2: assert NUL < 'A' and 'A' < DEL and DEL < C128;
  p3: assert newline'length = 2 and newline(1) = CR;
  p4: assert greeting'length = 6 and greeting(6) = NUL;
  p5: assert character'right = 'ÿ' and character'high = 'ÿ';
  p6: assert y;
end;
