-- IEEE 1076-2008 9.2.5, 9.3.2: the type of a concatenation of two
-- string literals comes from the context, here string; the type
-- checker defaults it to std_logic_vector and then rejects the
-- characters
entity string_concat1 is
  port(y : out bit);
end;
architecture rtl of string_concat1 is
  constant message : string := "This is string " & "3";
begin
  y <= '1';
  p1: assert message'length = 16;
  p2: assert message(16) = '3';
end;
