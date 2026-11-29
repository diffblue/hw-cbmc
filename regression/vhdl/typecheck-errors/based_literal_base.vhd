-- IEEE 1076-2008 15.5.3: the base of a based literal is in the range
-- 2 to 16
entity based_literal_base is port(o : out integer); end;
architecture rtl of based_literal_base is
begin
  o <= 17#10#;
end;
