# Sourced in a subshell by step 67 after the public build passes.
src="$REPO/Lessons/companion"
dst=/opt/cascade-talk
config=/etc/cascade-talk/talk.json
fragment="$CADDY_ETC/apps-available/talk.site.caddy"
install -d -m 755 -o root -g root "$dst"
install -m 644 "$src"/{service.py,atlas.py,index.html,chat.css,chat.js,invitation.txt,inventory.json} "$dst/"
install -m 644 "$src/cascade-talk.service" /etc/systemd/system/
install -d -m 700 -o root -g root /etc/cascade-talk
if [ ! -f "$config" ] || ! _caddy_points_here talk.cascadelab.dev; then
  log "Companion disabled; requires dedicated credentials, pilot grant and talk DNS"
  if [ -e "$fragment" ]; then
    cmp -s "$fragment" "$src/talk.site.caddy" || die "unexpected talk fragment"
    rm "$fragment"
    systemctl disable --now cascade-talk
  fi
  exit 0
fi
[ "$(stat -c %u:%a "$config")" = 0:600 ] || die "talk configuration must be root-only"
ensure_user cascade-talk /var/lib/cascade-talk
/usr/bin/python3 -I -c 'import aiohttp' 2>/dev/null || NEEDRESTART_MODE=l DEBIAN_FRONTEND=noninteractive apt-get install -y -q python3-aiohttp >/dev/null
systemctl daemon-reload
systemctl enable cascade-talk
systemctl restart cascade-talk
curl -fsS --unix-socket /run/talk/app.sock http://talk.cascadelab.dev/session | grep -q '"login": true' || die "talk eligibility failed"
[ ! -e "$fragment" ] || cmp -s "$fragment" "$src/talk.site.caddy" || die "unexpected talk fragment"
install -D -m 640 -g "$CADDY_GROUP" "$src/talk.site.caddy" "$fragment"
if ! bash "$DEPLOY_DIR/caddy_apply.sh" check; then
  rm -f "$fragment"
  die "talk held back to preserve other applications"
fi
sed -i 's/data-service="off"/data-service="ready"/' "$new/index.html"
