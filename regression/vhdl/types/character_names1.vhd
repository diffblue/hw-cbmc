-- IEEE 1076-2008 16.3: the non-graphic characters of type character
-- are identifiers such as NUL, CR and LF
entity character_names1 is
  port(y : out boolean);
end;
architecture rtl of character_names1 is
  constant terminator : character := NUL;
  constant newline : string := CR & LF;
begin
  y <= terminator = NUL;
  p1: assert character'pos(NUL) = 0;
  p2: assert newline'length = 2;
  p3: assert y;
end;
