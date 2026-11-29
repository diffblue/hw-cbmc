-- IEEE 1076-2008 9.2.2: the operand of a unary logical operator is a
-- one-dimensional array of bit, boolean or std_ulogic, not a record
entity reduction_record is
  port(b : out bit);
end;
architecture rtl of reduction_record is
  type rec_t is record
    x : bit;
    y : bit;
  end record;
  signal r : rec_t;
begin
  b <= or r;
end;
