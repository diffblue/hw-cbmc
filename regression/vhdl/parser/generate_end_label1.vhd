-- IEEE 1076-2008 11.8: a label at the end of a generate statement body
-- shall repeat the alternative label
entity generate_end_label1 is end;
architecture rtl of generate_end_label1 is
  signal y : bit;
begin
  g1: if fast : true generate
    y <= '1';
  end slow;
  end generate;
end;
