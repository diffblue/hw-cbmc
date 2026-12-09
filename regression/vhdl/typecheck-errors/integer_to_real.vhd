-- IEEE 1076-2008 9.3.2: an integer literal is not a real; write 1.0
entity integer_to_real is
end;
architecture rtl of integer_to_real is
  constant r : real := 1;
begin
end;
