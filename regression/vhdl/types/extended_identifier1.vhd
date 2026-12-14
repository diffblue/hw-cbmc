-- IEEE 1076-2008 15.4.3: extended identifiers are written between
-- backslashes, may contain any graphic character, are case sensitive,
-- and are distinct from basic identifiers: \Count\, \count\ and count
-- are three different names. A doubled backslash stands for one.
entity extended_identifier1 is
  port(\Clock Input\ : in bit; \count\ : out natural range 0 to 3);
end;
architecture rtl of extended_identifier1 is
  signal \Count\ : natural range 0 to 3 := 0;
  signal count : natural range 0 to 3 := 1;
  signal \a\\b\ : bit := '0';
begin
  \Process\: process(\Clock Input\)
  begin
    if \Clock Input\'event and \Clock Input\ = '1' then
      \Count\ <= count;
    end if;
  end process \Process\;
  \count\ <= \Count\;
  p1: assert count = 1;
  p2: assert \a\\b\ = '0';
end;
