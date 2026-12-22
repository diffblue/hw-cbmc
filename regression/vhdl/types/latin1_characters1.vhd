-- IEEE 1076-2008 15.6, 15.7, 16.3: the graphic characters of ISO 8859-1
-- with codes 160 to 255 in character and string literals; this file is
-- UTF-8 encoded
entity latin1_characters1 is
  port(y : out boolean);
end;
architecture rtl of latin1_characters1 is
  constant e_acute : character := 'é';
  constant word : string := "café";
  constant nbsp : character := ' ';
begin
  y <= e_acute = word(4);
  p1: assert word'length = 4 and word(4) = 'é';
  p2: assert 'A' < e_acute and e_acute < 'ÿ';
  p3: assert DEL < nbsp and C159 < nbsp and nbsp < '¡';
  p4: assert y;
end;
