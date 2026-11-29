-- IEEE 1076-2008 9.2.5, 9.3.2: the type of a concatenation of two
-- string literals comes from the context, here string
entity string_concat1 is
  port(y : out bit);
end;
architecture rtl of string_concat1 is
  constant message : string := "This is string " & "3";
  constant abc : string := "ab" & 'c';
  constant xyz : string := 'x' & "yz";
  constant pq : string := 'p' & 'q';
  constant long : string := "a" & "b" & 'c' & "d";
begin
  y <= '1';
  p1: assert message'length = 16;
  p2: assert message(16) = '3';
  p3: assert abc'length = 3 and abc(1) = 'a' and abc(3) = 'c';
  p4: assert xyz'length = 3 and xyz(1) = 'x' and xyz(3) = 'z';
  p5: assert pq'length = 2 and pq(2) = 'q';
  p6: assert long'length = 4 and long(4) = 'd';
end;
