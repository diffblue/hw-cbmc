-- IEEE 1076-2008 11.8: a generate statement body ends at most once
entity generate_end_twice1 is end;
architecture rtl of generate_end_twice1 is
  signal y : bit;
begin
  g1: if true generate
    y <= '1';
  end;
  end;
  end generate;
end;
