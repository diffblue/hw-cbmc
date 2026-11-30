-- IEEE 1076-2008 9.3.2: a real literal is of a floating-point type;
-- there is no implicit conversion to integer
entity real_to_integer is
end;
architecture rtl of real_to_integer is
  constant n : integer := 1.0;
begin
end;
