-- IEEE 1076-2008 15.7: a double quote inside a string literal is
-- written as two double quotes. A string literal is a one-dimensional
-- array of a character type (9.3.2).
entity string_doubled_quote1 is
  port(i : in natural range 0 to 2; o : out boolean);
end;
architecture rtl of string_doubled_quote1 is
  type ch is ('"', 'a', '\');
  type str is array (0 to 2) of ch;
  constant c : str := "a""a";
  constant d : str := """""""";
  signal s : str := c;
begin
  o <= s(i) = '"';
  p1: assert c(1) = '"';
  p2: assert d(0) = '"' and d(1) = '"' and d(2) = '"';
  p3: assert c(0) /= '\';
end;
